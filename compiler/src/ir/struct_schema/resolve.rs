//! Resolve dependency order and assign byte offsets to every field.

use super::{
    FlatLeaf, MAX_STRUCT_FIELDS, MAX_VALUE_WIDTH, NestedField, StructField, StructFieldTy,
    StructLayout, StructSchema, VarField, scalar_wire_size,
};
use crate::rt::ValueTy;
use std::collections::HashMap;
use std::rc::Rc;
use sys::{Error, Ret};

/// Only this error can be retried while resolving a declaration group.
const UNRESOLVED_STRUCT: &str = "fitsh.unresolved_struct";

/// Resolve one struct's declared fields against `group` (the scope's
/// already-resolved schemas). `stack` carries the in-progress chain for
/// recursion detection (D-S7: the schema graph must be acyclic).
///
/// On success also returns the zero-byte tool-side warnings produced at the
/// schema (currently the CHANGES C1/D2-a oversized-struct advisory); errors
/// carry no warnings.
pub fn resolve_struct(
    name: &str,
    fields: &[StructField],
    group: &HashMap<String, Rc<StructSchema>>,
    stack: &mut Vec<String>,
) -> Ret<(StructSchema, Vec<String>)> {
    if fields.is_empty() {
        return fail!(
            "struct '{}' cannot be empty: a struct needs at least one field (plan §8.3 D-S8)",
            name
        );
    }
    let mut seen = std::collections::HashSet::new();
    for f in fields {
        if !seen.insert(f.name.clone()) {
            return fail!("struct '{}' declares duplicate field '{}'", name, f.name);
        }
    }
    if fields.len() > MAX_STRUCT_FIELDS {
        return fail!(
            "struct '{}' declares {} fields, over the {}-field limit: construction lowers \
             the field list to one packed component (`PACKLIST`) and the interpreter caps \
             a packed component at {} items, faulting `OutOfCompoLen` at runtime — split \
             the struct or merge fields (CHANGES C10/D14-a: schema-period gate over a \
             runtime-only limit)",
            name,
            fields.len(),
            MAX_STRUCT_FIELDS,
            MAX_STRUCT_FIELDS
        );
    }
    if stack.iter().any(|n| n == name) {
        let chain: Vec<&str> = stack.iter().map(|s| s.as_str()).collect();
        return fail!(
            "recursive struct declaration detected: {} -> {} (plan §8.3 D-S7: the struct \
             schema graph must be acyclic)",
            chain.join(" -> "),
            name
        );
    }

    enum Plan {
        Fixed {
            leaf: FlatLeaf,
            inner: Option<Rc<StructSchema>>,
        },
    }

    let mut has_variable = false;
    let mut fixed_plans: Vec<Plan> = Vec::new();
    let mut var_names: Vec<String> = Vec::new();
    for f in fields {
        match &f.ty {
            StructFieldTy::Scalar(ty) => {
                if *ty == ValueTy::Bytes {
                    has_variable = true;
                    var_names.push(f.name.clone());
                    continue;
                }
                let size = scalar_wire_size(*ty).ok_or_else(|| {
                    sys::Error::fault(format!(
                        "struct '{}': field '{}' has type '{}' which has no fixed wire width \
                         (plan §8.3 D-S7: struct fields are fixed-width scalars, `bytes`, or \
                         nested fixed-width structs)",
                        name,
                        f.name,
                        ty.name()
                    ))
                })?;
                fixed_plans.push(Plan::Fixed {
                    leaf: FlatLeaf {
                        path: vec![f.name.clone()],
                        ty: *ty,
                        offset: 0,
                        size,
                    },
                    inner: None,
                });
            }
            StructFieldTy::Nested(inner_name) => {
                let Some(inner) = group.get(inner_name) else {
                    return Err(sys::errf!(
                        "struct '{}' nests '{}', which is not a declared struct in scope \
                         (plan §8.3 D-S7)",
                        name,
                        inner_name
                    )
                    .with_extra_class(UNRESOLVED_STRUCT));
                };
                if !inner.is_fixed() {
                    return fail!(
                        "struct '{}' nests '{}', which is variable-length (has a `bytes` \
                         field): variable-nests-variable is forbidden in v1 (plan §8.3 D-S7)",
                        name,
                        inner_name
                    );
                }
                let size = inner.fixed_size().unwrap_or(0);
                fixed_plans.push(Plan::Fixed {
                    leaf: FlatLeaf {
                        path: vec![f.name.clone()],
                        ty: ValueTy::Bytes,
                        offset: 0,
                        size,
                    },
                    inner: Some(inner.clone()),
                });
            }
        }
    }

    // Lay out: fixed fields first (static offsets, declaration order kept),
    // then the variable fields (V1 law, declaration order kept).
    let mut offset = 0usize;
    let mut direct_leaves: Vec<FlatLeaf> = Vec::new();
    let mut nested: Vec<NestedField> = Vec::new();
    for p in &fixed_plans {
        let Plan::Fixed { leaf, inner } = p;
        let mut l = leaf.clone();
        l.offset = offset;
        offset += l.size;
        if let Some(schema) = inner {
            nested.push(NestedField {
                name: l.path[0].clone(),
                offset: l.offset,
                size: l.size,
                schema: schema.clone(),
            });
        }
        direct_leaves.push(l);
    }

    // Flatten nested struct leaves into the access plan (S8): each inner
    // leaf appears at `outer_offset + inner_offset` under the joined path.
    // The whole-sub-struct leaf itself stays a direct leaf too. Iterate
    // `nested` (not the plans): it alone carries the rebased offset and the
    // schema, already aligned by the layout pass above — pairing the plans
    // positionally would misalign whenever a scalar field precedes a nested
    // one. Inner layouts are Fixed by the nest gate, and each inner resolved
    // AFTER its own inners (group dependency order), so one prefixing pass
    // flattens arbitrary depth transitively.
    let mut all_leaves = direct_leaves.clone();
    for inner in &nested {
        let StructLayout::Fixed { leaves, .. } = &inner.schema.layout else {
            continue; // unreachable: the nest gate rejects varlen inners
        };
        for l in leaves {
            let mut path = Vec::with_capacity(1 + l.path.len());
            path.push(inner.name.clone());
            path.extend(l.path.iter().cloned());
            all_leaves.push(FlatLeaf {
                path,
                ty: l.ty,
                offset: inner.offset + l.offset,
                size: l.size,
            });
        }
    }

    let layout = if has_variable {
        let vars = var_names
            .iter()
            .enumerate()
            .map(|(i, name)| VarField {
                name: name.clone(),
                var_index: i,
            })
            .collect();
        StructLayout::Varlen {
            head: offset,
            leaves: all_leaves,
            vars,
        }
    } else {
        StructLayout::Fixed {
            size: offset,
            leaves: all_leaves,
        }
    };

    // Width gates (CHANGES C10 item 3 + C1/D2-a static half): the value form
    // addresses its buffer in a single u8 domain, so a fixed-width total and
    // every field offset must stay within [`MAX_VALUE_WIDTH`]. Both are
    // compile-time constants — reject here at the schema instead of leaving
    // a runtime trap. A varlen (`bytes`) total is dynamic and stays with the
    // runtime assembly guard (D3-a); only the fixed head is known here, and
    // a head over the envelope gets the zero-byte oversized-struct advisory
    // (warning, not a rejection: the struct stays constructible, its frozen
    // width merely loses every load path — CHANGES C1/D2-a note).
    let mut warnings: Vec<String> = Vec::new();
    match &layout {
        StructLayout::Fixed { size, .. } if *size > MAX_VALUE_WIDTH => {
            let detail = match direct_leaves.iter().find(|l| l.offset > MAX_VALUE_WIDTH) {
                Some(l) => format!(
                    "; field '{}' starts at offset {}, over the {}-byte offset domain",
                    l.path[0], l.offset, MAX_VALUE_WIDTH
                ),
                None => {
                    match direct_leaves
                        .iter()
                        .find(|l| l.offset + l.size > MAX_VALUE_WIDTH)
                    {
                        Some(l) => format!(
                            "; field '{}' at offset {} ends at {}, over the envelope",
                            l.path[0],
                            l.offset,
                            l.offset + l.size
                        ),
                        // Unreachable: `size` is the sum of the leaf sizes,
                        // so some leaf must cross the boundary.
                        None => String::new(),
                    }
                }
            };
            return fail!(
                "struct '{}' is a fixed-width struct of {} bytes, over the {}-byte \
                 value-form envelope{}: total fixed length and every field offset must \
                 stay within {} — split the struct or move bulk fields behind `bytes` \
                 fields (CHANGES C1/D2-a: static gate over a compile-time-constant width)",
                name,
                size,
                MAX_VALUE_WIDTH,
                detail,
                MAX_VALUE_WIDTH
            );
        }
        StructLayout::Varlen { head, .. } if *head > MAX_VALUE_WIDTH => {
            warnings.push(format!(
                "struct '{}': the fixed head alone is {} bytes, over the {}-byte \
                 value-form envelope — the struct stays constructible, but its frozen / \
                 value-form width is at least {} bytes, so `as bytes` / `as {}` freeze, \
                 value-form storage and kernel-argument paths can never load it; split \
                 the struct or move bulk fields behind `bytes` fields (CHANGES C1/D2-a \
                 note: oversized struct, constructible but not freezable)",
                name, head, MAX_VALUE_WIDTH, head, name
            ));
        }
        _ => {}
    }

    Ok((
        StructSchema {
            name: name.to_string(),
            fields: fields.to_vec(),
            layout,
            nested,
        },
        warnings,
    ))
}

/// Resolve a whole declaration group (one scope's `name -> fields` list,
/// resolved against `outer`) into `Rc` schemas. Dependency order is found by
/// iterated resolution (forward references within the group); cycles and
/// other shape errors surface as their directed errors.
pub fn resolve_struct_group(
    decls: &[(String, Vec<StructField>)],
    outer: &HashMap<String, Rc<StructSchema>>,
) -> Ret<HashMap<String, Rc<StructSchema>>> {
    resolve_struct_group_with_warnings(decls, outer).map(|(group, _)| group)
}

/// Same as [`resolve_struct_group`], also returning the zero-byte tool-side
/// warnings gathered at the schema (CHANGES C1/D2-a oversized-struct
/// advisory). Error behavior is identical.
pub fn resolve_struct_group_with_warnings(
    decls: &[(String, Vec<StructField>)],
    outer: &HashMap<String, Rc<StructSchema>>,
) -> Ret<(HashMap<String, Rc<StructSchema>>, Vec<String>)> {
    let mut group = outer.clone();
    let mut warnings: Vec<String> = Vec::new();
    let mut pending: Vec<(String, Vec<StructField>)> = decls.to_vec();
    while !pending.is_empty() {
        let mut progressed = false;
        let mut next: Vec<(String, Vec<StructField>)> = Vec::new();
        let mut last_err: Option<Error> = None;
        for (name, fields) in &pending {
            let mut stack = Vec::new();
            match resolve_struct(name, fields, &group, &mut stack) {
                Ok((schema, ws)) => {
                    group.insert(name.clone(), Rc::new(schema));
                    warnings.extend(ws);
                    progressed = true;
                }
                Err(e) => {
                    // A nested-name miss inside this group stays pending for
                    // the next pass (forward reference); anything else is a
                    // real error reported right away.
                    if e.is(UNRESOLVED_STRUCT) {
                        next.push((name.clone(), fields.clone()));
                        last_err = Some(e);
                    } else {
                        return Err(e);
                    }
                }
            }
        }
        if !progressed {
            // Nothing resolved this pass. If a remaining decl nests a name
            // that only exists among the pending decls, the "miss" is really
            // a recursion cycle (self/cross reference never satisfiable in
            // dependency order) — report it as the D-S7 recursion error.
            let pending_names: Vec<&str> = next.iter().map(|(n, _)| n.as_str()).collect();
            for (name, fields) in &next {
                for f in fields {
                    if let StructFieldTy::Nested(inner) = &f.ty {
                        if pending_names.contains(&inner.as_str()) {
                            return fail!(
                                "recursive struct declaration detected: {} -> {} (plan §8.3 D-S7: \
                                 the struct schema graph must be acyclic)",
                                name,
                                inner
                            );
                        }
                    }
                }
            }
            // Genuinely undeclared names — report the stored miss.
            return Err(
                last_err.unwrap_or_else(|| sys::Error::fault("struct group could not be resolved"))
            );
        }
        pending = next;
    }
    Ok((group, warnings))
}
