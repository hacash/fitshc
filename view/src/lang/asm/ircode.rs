use crate::ir::*;
use crate::rt::Bytecode::*;
use crate::rt::{
    AsmTok, Bytecode, TokCursor, assemble_bytecode_asm_nested, check_asm_indent,
    disassemble_bytecode_for, lex_asm, parse_ir_operands, print_ir_operands,
};
use sys::*;

pub fn disassemble_ircode_for(codes: &[u8], hosts: vmwire::catalog::HostInterface) -> Ret<String> {
    let block = super::parse_asm_body(codes)?;
    let mut out = String::new();
    print_block_wrapper(&block, 0, &mut out, hosts)?;
    Ok(out)
}

fn print_block_wrapper(
    block: &IRNodeArray,
    indent: usize,
    out: &mut String,
    hosts: vmwire::catalog::HostInterface,
) -> Ret<()> {
    out.push_str(&format!("{}ir_block {{\n", pad(indent)));
    for child in &block.subs {
        print_node(&**child, indent + 1, out, hosts)?;
        if !out.ends_with('\n') {
            out.push('\n');
        }
    }
    out.push_str(&format!("{}}}", pad(indent)));
    Ok(())
}

fn pad(indent: usize) -> String {
    crate::rt::ASM_INDENT.repeat(indent)
}

fn print_node(
    node: &VmIR,
    indent: usize,
    out: &mut String,
    hosts: vmwire::catalog::HostInterface,
) -> Ret<()> {
    let (inst, imm, kids) = ir_parts(node)?;
    if inst == IRBYTECODE {
        let inner = disassemble_bytecode_for(&imm, hosts)?;
        out.push_str(&format!("{}ir_bytecode {{\n", pad(indent)));
        for line in inner.lines() {
            if line.is_empty() {
                continue;
            }
            out.push_str(&format!("{}{}\n", pad(indent + 1), line.trim_start()));
        }
        out.push_str(&format!("{}}}", pad(indent)));
        return Ok(());
    }
    if matches!(inst, IRBLOCK | IRBLOCKR | IRLIST) {
        out.push_str(&format!("{}{} {{\n", pad(indent), inst.metadata().intro));
        for kid in kids {
            print_node(kid, indent + 1, out, hosts)?;
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out.push_str(&format!("{}}}", pad(indent)));
        return Ok(());
    }
    let intro = inst.metadata().intro;
    let ops = print_ir_operands(inst, &imm, hosts)?;
    out.push_str(&pad(indent));
    out.push_str(intro);
    if !ops.is_empty() {
        out.push(' ');
        out.push_str(&ops);
    }
    for kid in kids {
        out.push_str(" {");
        let mut inner = String::new();
        print_node(kid, 0, &mut inner, hosts)?;
        if inner.contains('\n') {
            out.push('\n');
            for line in inner.lines() {
                out.push_str(&pad(indent + 1));
                out.push_str(line.trim_start());
                out.push('\n');
            }
            out.push_str(&pad(indent));
            out.push('}');
        } else {
            out.push(' ');
            out.push_str(&inner);
            out.push_str(" }");
        }
    }
    Ok(())
}

fn ir_parts(node: &VmIR) -> Ret<(Bytecode, Vec<u8>, Vec<&VmIR>)> {
    let mut imm = Vec::new();
    let op = match node {
        IR::Bytecodes(n) => {
            imm = n.codes.clone();
            IRBYTECODE
        }
        IR::Array(n) => n.inst,
        IR::Leaf(n) => n.inst,
        IR::Param1(n) => {
            imm.push(n.para);
            n.inst
        }
        IR::Param2(n) => {
            imm.extend(n.para);
            n.inst
        }
        IR::Params(n) => {
            imm = n.para.clone();
            n.inst
        }
        IR::Single(n) => n.inst,
        IR::Double(n) => n.inst,
        IR::Triple(n) => n.inst,
        IR::Quad(n) => n.inst,
        IR::Quint(n) => n.inst,
        IR::Param1Single(n) => {
            imm.push(n.para);
            n.inst
        }
        IR::Param2Single(n) => {
            imm.extend(n.para);
            n.inst
        }
        IR::ParamsSingle(n) => {
            imm = n.para.clone();
            n.inst
        }
        IR::Param1Double(n) => {
            imm.push(n.para);
            n.inst
        }
        IR::Param1Triple(n) => {
            imm.push(n.para);
            n.inst
        }
        IR::Param1Quad(n) => {
            imm.push(n.para);
            n.inst
        }
        IR::Leave { depth, .. } => {
            imm.push(*depth);
            IRLEAVE
        }
        IR::Ext(x) => match *x {},
        IR::Empty(_) | IR::TopStackValue(_) => {
            return fail!("unsupported IR node for assembler print");
        }
    };
    Ok((op, imm, node.children()))
}

pub fn assemble_ircode_asm(text: &str) -> Ret<Vec<u8>> {
    check_asm_indent(text)?;
    let toks = lex_asm(text)?;
    let mut cur = TokCursor::new(text, &toks);
    let mut body = Vec::new();
    if is_outer_ir_block(&cur) {
        cur.next();
        cur.expect_lbrace()?;
        while !matches!(cur.peek(), Some(AsmTok::RBrace) | None) {
            body.extend(emit_ir_node(&mut cur, 0, 0, &mut Vec::new())?);
        }
        cur.expect_rbrace()?;
        if !cur.is_empty() {
            return fail!("trailing tokens after ir_block");
        }
    } else {
        while !cur.is_empty() {
            body.extend(emit_ir_node(&mut cur, 0, 0, &mut Vec::new())?);
        }
    }
    super::parse_asm_body(&body)?;
    Ok(body)
}

fn is_outer_ir_block(cur: &TokCursor) -> bool {
    matches!(cur.peek(), Some(AsmTok::Ident(s)) if Bytecode::parse_intro(s) == Some(IRBLOCK))
}

fn emit_ir_node(
    cur: &mut TokCursor,
    depth: usize,
    loop_depth: usize,
    blocks: &mut Vec<Bytecode>,
) -> Ret<Vec<u8>> {
    if depth > 32 {
        return fail!("IR node over depth");
    }
    let name = match cur.next().map(|t| &t.tok) {
        Some(AsmTok::Ident(s)) => s.clone(),
        other => return fail!("expected instruction, got {:?}", other),
    };
    let Some(inst) = Bytecode::parse_intro(&name) else {
        return fail!("bytecode {} not found", name);
    };
    if matches!(inst, IRBREAK | IRCONTINUE) && loop_depth == 0 {
        return fail!("{:?} is only valid inside a while loop body", inst);
    }
    match inst {
        IRLEAVE => {
            let imm = parse_ir_operands(cur, inst)?;
            let mut out = vec![IRLEAVE as u8, imm[0]];
            // A value belongs to the leave only when its target is a result
            // block. Do not consume a subsequent statement as its argument.
            if blocks.iter().rev().nth(usize::from(imm[0])) == Some(&IRBLOCKR) {
                out.extend(emit_braced_child(cur, depth + 1, loop_depth, blocks)?);
            }
            Ok(out)
        }
        IRBYTECODE => {
            let (inner, next) = cur.brace_inner_src()?;
            cur.set_pos(next);
            let codes = assemble_bytecode_asm_nested(inner)?;
            let node = IRNodeBytecodes::new(codes).map_err(|e| Error::fault(e.to_string()))?;
            let mut out = vec![IRBYTECODE as u8];
            out.extend_from_slice(&(node.codes.len() as u16).to_be_bytes());
            out.extend_from_slice(&node.codes);
            Ok(out)
        }
        IRLIST | IRBLOCK | IRBLOCKR => {
            cur.expect_lbrace()?;
            let mut kids = Vec::new();
            if inst != IRLIST {
                blocks.push(inst);
            }
            while !matches!(cur.peek(), Some(AsmTok::RBrace) | None) {
                kids.push(emit_ir_node(cur, depth + 1, loop_depth, blocks)?);
            }
            cur.expect_rbrace()?;
            if inst != IRLIST {
                blocks.pop();
            }
            if inst == IRBLOCKR && kids.is_empty() {
                return fail!("empty block expr");
            }
            if kids.len() > u16::MAX as usize {
                return fail!("too many IR children");
            }
            let mut out = vec![inst as u8];
            out.extend_from_slice(&(kids.len() as u16).to_be_bytes());
            for k in kids {
                out.extend(k);
            }
            Ok(out)
        }
        IRIF | IRIFR => {
            let a = emit_braced_child(cur, depth + 1, loop_depth, blocks)?;
            let b = emit_braced_child(cur, depth + 1, loop_depth, blocks)?;
            let c = emit_braced_child(cur, depth + 1, loop_depth, blocks)?;
            let mut out = vec![inst as u8];
            out.extend(a);
            out.extend(b);
            out.extend(c);
            Ok(out)
        }
        IRWHILE => {
            let cond = emit_braced_child(cur, depth + 1, loop_depth, blocks)?;
            let body = emit_braced_child(cur, depth + 1, loop_depth + 1, blocks)?;
            let mut out = vec![inst as u8];
            out.extend(cond);
            out.extend(body);
            Ok(out)
        }
        _ => {
            let meta = inst.metadata();
            let kids = match meta.input {
                0 | 255 => 0usize,
                n @ 1..=5 => n as usize,
                i => return fail!("invalid irnode {:?} of ps={} i={}", inst, meta.param, i),
            };
            let imm = if meta.param == 0 {
                vec![]
            } else {
                parse_ir_operands(cur, inst)?
            };
            if kids == 0 {
                let mut out = vec![inst as u8];
                out.extend(imm);
                Ok(out)
            } else {
                emit_prefix_kids(inst, imm, kids, cur, depth, loop_depth, blocks)
            }
        }
    }
}

fn emit_prefix_kids(
    inst: Bytecode,
    imm: Vec<u8>,
    n: usize,
    cur: &mut TokCursor,
    depth: usize,
    loop_depth: usize,
    blocks: &mut Vec<Bytecode>,
) -> Ret<Vec<u8>> {
    let mut out = vec![inst as u8];
    out.extend(imm);
    for _ in 0..n {
        out.extend(emit_braced_child(cur, depth + 1, loop_depth, blocks)?);
    }
    Ok(out)
}

fn emit_braced_child(
    cur: &mut TokCursor,
    depth: usize,
    loop_depth: usize,
    blocks: &mut Vec<Bytecode>,
) -> Ret<Vec<u8>> {
    cur.expect_lbrace()?;
    let bytes = emit_ir_node(cur, depth, loop_depth, blocks)?;
    cur.expect_rbrace()?;
    Ok(bytes)
}
