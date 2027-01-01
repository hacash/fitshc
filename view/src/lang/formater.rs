/// Render high-level syntax using the same precedence, names and indentation
/// as the surrounding VM expressions. Only the frontend knows these nodes.
pub trait PrintExtension: IRExtension + Clone + Sized {
    /// Recompiling the printed high-level expressions allocates their own
    /// hidden temporaries. A VM-only body has no such source declarations.
    const REBUILDS_LOCALS: bool = false;

    /// Temporaries allocated implicitly when this operation is reparsed,
    /// followed by the source inputs that may declare locals of their own.
    fn frame_inputs(&self) -> (std::ops::Range<u8>, Vec<&IR<Self>>) {
        (0..0, Vec::new())
    }

    /// An explicit local type affects how subsequent field accesses compile.
    fn local_type(&self) -> Option<String> {
        None
    }

    /// Resolve optional names against this frozen source tree. The frontend
    /// validates occurrence positions and literal bytes before returning them.
    fn source_constants<'a>(
        _body: &'a IRNodeArray<Self>,
        _map: &'a SourceMap,
    ) -> Vec<(&'a IR<Self>, &'a std::sync::Arc<str>)> {
        Vec::new()
    }

    fn print_extension(&self, formatter: &Formater<'_, Self>) -> String;
    fn parenthesized(&self) -> bool {
        false
    }
}

impl PrintExtension for Infallible {
    fn print_extension(&self, _: &Formater<'_, Self>) -> String {
        match *self {}
    }
}

/// A borrowed expression or a whole block returned by the IR decoder.
pub enum PrintTarget<'a, X> {
    Node(&'a IR<X>),
    Block(&'a IRNodeArray<X>),
}

impl<'a, X> From<&'a IR<X>> for PrintTarget<'a, X> {
    fn from(node: &'a IR<X>) -> Self {
        Self::Node(node)
    }
}

impl<'a, X> From<&'a IRNodeArray<X>> for PrintTarget<'a, X> {
    fn from(block: &'a IRNodeArray<X>) -> Self {
        Self::Block(block)
    }
}

/// Only used during a print. Depth counts explicit blocks between an
/// early value write and its result block, independently of indentation.
#[derive(Clone, Copy)]
struct ResultExit {
    slot: u8,
    depth: usize,
}

#[derive(Default)]
struct ExitShape {
    writes: bool,
    overlaps: bool,
    other_exit: bool,
}

impl ResultExit {
    fn nested(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }

    fn written_value<X>(self, node: &IR<X>) -> Option<&IR<X>> {
        let put = node.as_param1_single()?;
        (put.inst == Bytecode::PUT && put.para == self.slot).then_some(&*put.subx)
    }

    fn early_value<X>(self, block: &IRNodeArray<X>) -> Option<&IR<X>> {
        if block.inst == Bytecode::IRBLOCK
            && let [put, leave] = block.subs.as_slice()
            && matches!(&**leave, IR::IRLEAVE { depth, value: None } if usize::from(*depth) == self.depth)
        {
            return self.written_value(put);
        }
        None
    }

    fn inspect<X: PrintExtension>(self, node: &IR<X>, shape: &mut ExitShape) {
        use Bytecode::*;
        if let Some(value) = node.as_array().and_then(|a| self.early_value(a)) {
            shape.writes = true;
            self.nested().inspect(value, shape);
            return;
        }
        if let IR::IRLEAVE { depth, .. } = node
            && usize::from(*depth) + 1 == self.depth
        {
            // A hand-written exit also targets this block. It cannot
            // acquire a value on the basis of a different branch's PUT.
            shape.other_exit = true;
        }
        if let Some(value) = self.written_value(node)
            && value
                .as_ext()
                .and_then(PrintExtension::local_type)
                .is_some()
        {
            shape.overlaps = true;
        }
        if let Some(ext) = node.as_ext() {
            let (temps, inputs) = ext.frame_inputs();
            shape.overlaps |= temps.contains(&self.slot);
            for input in inputs {
                self.inspect(input, shape);
            }
        } else {
            let children = if matches!(node.opcode(), Some(IRBLOCK | IRBLOCKR)) {
                self.nested()
            } else {
                self
            };
            node.for_each_child(|child| children.inspect(child, shape));
        }
    }
}

/// Handles descriptive decompilation and formatting logic.
#[derive(Clone)]
pub struct Formater<'a, X = Infallible> {
    hosts: vmwire::catalog::HostInterface,
    constants: Option<Rc<ConstantNames<X>>>,
    result_exit: Option<ResultExit>,
    policy: chain_policy::ChainPolicy,
    opt: PrintOption<'a>,
}

// Nodes stay borrowed for one print session. Display order can differ from
// source preorder, so index only the constants in that session. No addresses
// are persisted in the source map or used to access an operand.
type ConstantNames<X> = std::collections::HashMap<*const IR<X>, std::sync::Arc<str>>;

#[derive(Clone)]
struct RecoveredLiteral {
    text: String,
    ty: Option<ValueTy>,
}

impl<'a, X: PrintExtension> Formater<'a, X> {
    /// A parenthesized first and last operand do not enclose the expression.
    /// Only reuse a pair whose matching close is the final token.
    fn is_grouped(text: &str) -> bool {
        let Some(inner) = text.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
            return false;
        };
        let mut depth = 0;
        let mut quote = None;
        let mut bytes = inner.bytes();
        while let Some(byte) = bytes.next() {
            if let Some(q) = quote {
                if byte == b'\\' {
                    bytes.next();
                } else if byte == q {
                    quote = None;
                }
                continue;
            }
            match byte {
                b'"' | b'\'' | b'\x60' => quote = Some(byte),
                b'(' => depth += 1,
                b')' if depth == 0 => return false,
                b')' => depth -= 1,
                _ => {}
            }
        }
        depth == 0 && quote.is_none()
    }

    fn ensure_braced_block(&self, s: &str) -> String {
        let t = s.trim();
        if t.starts_with("({") && Self::is_grouped(t) {
            return t[1..t.len() - 1].trim().to_owned();
        }
        maybe!(t.starts_with('{'), t.to_owned(), format!("{{ {} }}", t))
    }

    fn ensure_else_body(&self, s: &str) -> String {
        let t = s.trim();
        if (t.starts_with("({") || t.starts_with("(if ")) && Self::is_grouped(t) {
            return t[1..t.len() - 1].trim().to_owned();
        }
        maybe!(
            t.starts_with('{') || t.starts_with("if "),
            t.to_owned(),
            format!("{{ {} }}", t)
        )
    }
    pub fn new(opt: &PrintOption<'a>, policy: chain_policy::ChainPolicy) -> Self {
        Self {
            opt: opt.clone(),
            hosts: Default::default(),
            constants: None,
            result_exit: None,
            policy,
        }
    }

    pub fn with_hosts(mut self, hosts: vmwire::catalog::HostInterface) -> Self {
        self.hosts = hosts;
        self
    }

    fn child(&self) -> Self {
        Self {
            hosts: self.hosts,
            constants: self.constants.clone(),
            result_exit: self.result_exit,
            policy: self.policy.clone(),
            opt: self.opt.child(),
        }
    }

    fn with_tab(&self, t: usize) -> Self {
        Self {
            hosts: self.hosts,
            constants: self.constants.clone(),
            result_exit: self.result_exit,
            policy: self.policy.clone(),
            opt: self.opt.with_tab(t),
        }
    }

    pub fn slot_name_display(&self, slot: u8) -> String {
        if let Some(name) = self
            .opt
            .declarations
            .parameters
            .and_then(|params| params.get(slot as usize))
        {
            return escape_ident_name(name);
        }
        // Suppressed slots are prelude-bound without a `param { ... }` line:
        // their map name is never declared in the output, so it must not be
        // referenced either (`$n` slot syntax needs no declaration).
        if self.opt.is_slot_name_suppressed(slot) {
            return format!("${}", slot);
        }
        if let Some(map) = self.opt.map {
            let param_count = map.param_names().map(|v| v.len()).unwrap_or(0);
            if (slot as usize >= param_count || self.opt.trim_param_unpack)
                && let Some(name) = map.slot(slot)
            {
                // A name that spells a reserved keyword is
                // rendered with its backtick escape so the decompiled
                // source is legal again and recompiles identically.
                return crate::lang::escape_ident_name(name);
            }
        }
        format!("${}", slot)
    }

    fn resolve_func_name(&self, sig: &[u8]) -> Option<String> {
        if sig.len() != 4 {
            return None;
        }
        let map = self.opt.map?;
        let mut key = [0u8; 4];
        key.copy_from_slice(sig);
        map.func(&key).cloned()
    }

    fn resolve_lib_name(&self, idx: u8) -> Option<String> {
        if !self.opt.resolve_lib_alias {
            return None;
        }
        let map = self.opt.map?;
        Some(map.lib(idx)?.name.clone())
    }

    fn format_func_sig(&self, sig: &[u8]) -> String {
        if let Some(func) = self.resolve_func_name(sig) {
            let calc = calc_func_sign(&func);
            if sig == &calc[..] {
                // A keyword-named function renders as `` `name` ``
                // — legal source in every position it prints (declaration
                // headers and selectors alike), same selector bytes.
                return crate::lang::escape_ident_name(&func);
            }
        }
        format!("0x{}", hex::encode(sig))
    }

    fn format_lib_chain_ref(&self, idx: u8) -> String {
        self.resolve_lib_name(idx)
            .unwrap_or_else(|| format!("lib({})", idx))
    }

    fn format_call_effect(&self, effect: EffectMode) -> &'static str {
        match effect {
            EffectMode::Edit => "edit",
            EffectMode::View => "view",
            EffectMode::Pure => "pure",
        }
    }

    fn format_call_target_ref(&self, target: CallTarget) -> String {
        match target {
            CallTarget::This => "this".to_string(),
            CallTarget::Self_ => "self".to_string(),
            CallTarget::Upper => "upper".to_string(),
            CallTarget::Super => "super".to_string(),
            CallTarget::Ext(idx) => self
                .resolve_lib_name(idx)
                .unwrap_or_else(|| format!("ext({})", idx)),
            CallTarget::Use(idx) => format!("use({})", idx),
        }
    }

    pub fn line_prefix(&self) -> String {
        self.opt.indent.repeat(self.opt.tab)
    }

    fn extract_const_usize(&self, node: &IR<X>) -> Option<usize> {
        use Bytecode::*;
        if let Some(leaf) = node.as_leaf() {
            return match leaf.inst {
                P0 => Some(0),
                P1 => Some(1),
                P2 => Some(2),
                P3 => Some(3),
                _ => None,
            };
        }
        if let Some(param1) = node.as_param1()
            && param1.inst == PU8
        {
            return Some(param1.para as usize);
        }
        if let Some(param2) = node.as_param2()
            && param2.inst == PU16
        {
            return Some(u16::from_be_bytes(param2.para) as usize);
        }
        if let Some(single) = node.as_single() {
            match single.inst {
                CU32 | CU64 | CU128 => {
                    if let Some(params) = single.subx.as_params() {
                        let para = &params.para;
                        if para.is_empty() {
                            return None;
                        }
                        let len = para[0] as usize;
                        if len > para.len().saturating_sub(1) {
                            return None;
                        }
                        if len == 0 {
                            return Some(0);
                        }
                        let mut value = 0u128;
                        for &b in &para[1..=len] {
                            value = (value << 8) | b as u128;
                        }
                        return Some(value as usize);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    /// Shared shape: `IRLISTR elem* count PACK*` where `count` encodes the number of `elem` nodes.
    fn try_irlist_packed_prefix<'subs>(
        &self,
        inst: Bytecode,
        subs: &'subs [Box<IR<X>>],
        pack: Bytecode,
    ) -> Option<(usize, &'subs [Box<IR<X>>])> {
        use Bytecode::*;
        if inst != IRLISTR {
            return None;
        }
        let num = subs.len();
        if num < 2 {
            return None;
        }
        let last = subs.last()?;
        let leaf = last.as_leaf()?;
        if leaf.inst != pack {
            return None;
        }
        let elem_n = num - 2;
        let count_node = subs.get(elem_n)?;
        let expected = self.extract_const_usize(&**count_node)?;
        if expected != elem_n {
            return None;
        }
        Some((elem_n, &subs[..elem_n]))
    }

    fn extract_map_elements(
        &self,
        inst: Bytecode,
        subs: &[Box<IR<X>>],
    ) -> Option<Vec<(String, String)>> {
        use Bytecode::*;
        let (count, prefix) = self.try_irlist_packed_prefix(inst, subs, PACKMAP)?;
        if count % 2 != 0 {
            return None;
        }
        let mut pairs = Vec::with_capacity(count / 2);
        for i in (0..count).step_by(2) {
            let k = self.print_inline(&*prefix[i]);
            let v = self.print_inline(&*prefix[i + 1]);
            pairs.push((k, v));
        }
        Some(pairs)
    }

    fn extract_packed_call_elements(
        &self,
        inst: Bytecode,
        subs: &[Box<IR<X>>],
    ) -> Option<Vec<String>> {
        use Bytecode::*;
        let (count, prefix) = self.try_irlist_packed_prefix(inst, subs, PACKTUPLE)?;
        if count <= 1 {
            return None;
        }
        let mut elems = Vec::with_capacity(count);
        for node in prefix {
            elems.push(self.print_inline(&**node));
        }
        Some(elems)
    }

    fn extract_args_elements(&self, inst: Bytecode, subs: &[Box<IR<X>>]) -> Option<Vec<String>> {
        use Bytecode::*;
        if subs.len() < 3 {
            return None;
        }
        let (count, prefix) = self.try_irlist_packed_prefix(inst, subs, PACKTUPLE)?;
        let mut elems = Vec::with_capacity(count);
        for node in prefix {
            elems.push(self.print_inline(&**node));
        }
        Some(elems)
    }

    fn extract_list_elements(&self, inst: Bytecode, subs: &[Box<IR<X>>]) -> Option<Vec<String>> {
        use Bytecode::*;
        let (count, prefix) = self.try_irlist_packed_prefix(inst, subs, PACKLIST)?;
        let mut elems = Vec::with_capacity(count);
        for node in prefix {
            elems.push(self.print_inline(&**node));
        }
        Some(elems)
    }

    fn format_fin_call(&self, inst: Bytecode, para: u8, args: &[&IR<X>]) -> Option<String> {
        let spec = fin_spec_lookup(inst, para).ok()?;
        if args.len() != spec.argc().ok()? as usize {
            return None;
        }
        for a in args {
            if !a.return_value() {
                return None;
            }
        }
        let args = args
            .iter()
            .map(|n| self.print_inline(*n))
            .collect::<Vec<_>>()
            .join(", ");
        Some(format!("{}{}({})", self.line_prefix(), spec.name, args))
    }

    fn format_fin_node(&self, node: &IR<X>) -> Option<String> {
        let parts = param1_multi_parts(node)?;
        self.format_fin_call(parts.inst, parts.para, &parts.args)
    }

    fn format_call_args(&self, args: &[String]) -> String {
        // Join on argument boundaries, not lines — block expressions legitimately contain
        // newlines, and line-splitting would corrupt the argument list / roundtrip.
        args.iter()
            .map(|s| s.trim())
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn extract_right_assoc_cat_args(&self, node: &IR<X>, expect: usize) -> Option<Vec<String>> {
        use Bytecode::*;
        if expect <= 1 {
            return None;
        }
        let mut parts: Vec<&IR<X>> = Vec::with_capacity(expect);
        let mut current: &IR<X> = node;
        loop {
            if parts.len() > expect {
                return None;
            }
            if let Some(double) = current.as_double()
                && double.inst == CAT
            {
                parts.push(&*double.subx);
                current = &*double.suby;
                continue;
            }
            parts.push(current);
            break;
        }
        if parts.len() != expect {
            return None;
        }
        Some(parts.into_iter().map(|n| self.print_inline(n)).collect())
    }

    fn collect_native_call_args(
        &self,
        node: &IR<X>,
        system_call: bool,
        expected_system_args: Option<usize>,
    ) -> Vec<String> {
        if system_call {
            if let Some(expect) = expected_system_args {
                if expect == 0 {
                    return vec![];
                }
                if expect == 1 {
                    return vec![self.print_inline(node)];
                }
                if expect > 1 {
                    if let Some(args) = self.extract_right_assoc_cat_args(node, expect) {
                        return args;
                    }
                    return vec![self.print_inline(node)];
                }
            }
            return vec![self.print_inline(node)];
        }
        // User calls: the compiler always packs the argv (`ArgPackMode::Packed`
        // in `syntax/call.rs`). Two or more source arguments become one
        // `PACKTUPLE` value, and a single argument is passed as-is. It never
        // auto-CATs a user call. So the two IR shapes must print differently:
        //
        // * packed argv (`PACKTUPLE`/`PACKLIST` array) -> flatten to
        //   `f(a, b, ...)`; recompiling packs the same tuple again.
        // * a `CAT` value -> keep it explicit (`f(a ++ b)`); printing it as
        //   `f(a, b)` would recompile to a *tuple*, a different value shape
        //   (and one a bytes-argument callee rejects).
        //
        // `IRLISTR` is left to `flatten_call_list` because it also covers real
        // list/map literals. Concat-argv *system* calls (native/action) take
        // the `system_call` branch above, where the compiler re-applies
        // `ArgPackMode::Concat`; printing those flat is required and faithful.
        if self.opt.flatten_call_list
            && let Some(list) = node.as_array()
            && let Some(elements) = self.extract_packed_call_elements(list.inst, &list.subs)
        {
            return elements;
        }
        vec![self.print_inline(node)]
    }

    fn trim_default_call_args(&self, args: &mut Vec<String>, node: &IR<X>) {
        use Bytecode::*;
        if !self.opt.hide_default_call_argv {
            return;
        }
        match node.bytecode() {
            x if x == PNIL as u8 => args.clear(),
            _ => {}
        }
    }

    fn build_call_args(
        &self,
        node: &IR<X>,
        system_call: bool,
        expected_system_args: Option<usize>,
    ) -> String {
        let mut args_list = self.collect_native_call_args(node, system_call, expected_system_args);
        self.trim_default_call_args(&mut args_list, node);
        self.format_call_args(&args_list)
    }

    fn format_kv_put(&self, node: &IR<X>) -> Option<String> {
        use Bytecode::*;
        let double = node.as_double()?;
        let code: Bytecode = Bytecode::try_from_u8(node.bytecode()).expect("valid IR opcode");
        let meta = match code {
            MPUT => MPUT.metadata(),
            MONCE => MONCE.metadata(),
            SPUT => SPUT.metadata(),
            _ => return None,
        };
        let key = self.print_inline(&*double.subx);
        let value = self.print_inline(&*double.suby);
        Some(format!(
            "{}{}({}, {})",
            self.line_prefix(),
            meta.intro,
            key,
            value
        ))
    }

    fn format_log_node(&self, node: &IR<X>) -> Option<String> {
        use Bytecode::*;
        let code: Bytecode = Bytecode::try_from_u8(node.bytecode()).expect("valid IR opcode");
        if !matches!(code, LOG1 | LOG2 | LOG3 | LOG4) {
            return None;
        }
        let args: Vec<String> = if let Some(d) = node.as_double() {
            vec![self.print_inline(&*d.subx), self.print_inline(&*d.suby)]
        } else if let Some(t) = node.as_triple() {
            vec![
                self.print_inline(&*t.subx),
                self.print_inline(&*t.suby),
                self.print_inline(&*t.subz),
            ]
        } else if let Some(q) = node.as_quad() {
            vec![
                self.print_inline(&*q.subx),
                self.print_inline(&*q.suby),
                self.print_inline(&*q.subz),
                self.print_inline(&*q.subw),
            ]
        } else if let Some(q) = node.as_quint() {
            vec![
                self.print_inline(&*q.suba),
                self.print_inline(&*q.subb),
                self.print_inline(&*q.subc),
                self.print_inline(&*q.subd),
                self.print_inline(&*q.sube),
            ]
        } else {
            return None;
        };
        Some(format!("{}log({})", self.line_prefix(), args.join(", ")))
    }

    /// Newlines are whitespace, including when an inline block is folded
    /// onto one line. Separate a leading index, call or constructor from
    /// a preceding expression that could consume it as a postfix.
    fn push_statement(buf: &mut String, previous: Option<&IR<X>>, text: &str) {
        let needs_separator = previous.is_some_and(|prev| match text.trim_start().chars().next() {
            // Even a statement if/while or a bare block goes through
            // expression parsing. A following '[' would index its result.
            Some('[') => !matches!(
                prev.opcode(),
                Some(IRBREAK | IRCONTINUE | IRBYTECODE | LOG1 | LOG2 | LOG3 | LOG4 | ABT | END)
            ),
            Some(delim @ ('(' | '{')) => {
                let end = buf.trim_end();
                let word = end
                    .rsplit(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '$')))
                    .next()
                    .unwrap_or_default();
                let prefix = &end[..end.len() - word.len()];
                end.ends_with('`')
                    || (word
                        .starts_with(|c: char| c.is_ascii_alphabetic() || matches!(c, '_' | '$'))
                        && !(delim == '{' && prefix.ends_with('.'))
                        && !prefix.ends_with(" as ")
                        && KwTy::build(word).is_err())
            }
            _ => false,
        });
        if needs_separator {
            buf.insert(buf.trim_end().len(), ';');
        }
        buf.push_str(text);
        buf.push('\n');
    }

    fn format_array_block(&self, arr: &IRNodeArray<X>) -> Option<String> {
        use Bytecode::*;
        let helper = DecompilationHelper::new(&self.opt);
        if !matches!(arr.inst, IRLIST | IRLISTR | IRBLOCK | IRBLOCKR) {
            return None;
        }
        let prefix = self.line_prefix();
        if matches!(arr.inst, IRLIST | IRLISTR) {
            // `l[i] += v`: IRLIST[value, receiver, index, bytecode{..}, POP].
            // Must be recognized before the generic list/tuple/map/log shapes.
            if let Some((value, receiver, index, op)) = Self::compound_item_assign_parts(arr) {
                let opstr = compound::assign_symbol(op)?;
                let mut recvstr = self.print_inline(receiver);
                if self.needs_postfix_lhs_wrap(receiver) {
                    let t = recvstr.trim();
                    if !Self::is_grouped(t) {
                        recvstr = format!("({})", t);
                    }
                }
                let idxstr = self.print_inline(index);
                let valstr = self.print_inline(value);
                return Some(format!(
                    "{}{}[{}] {} {}",
                    prefix, recvstr, idxstr, opstr, valstr
                ));
            }
            // `l += v` for slots without an `XOP` encoding (idx >= 64):
            // IRLIST[value, bytecode{GET idx; SWAP; op; PUT idx}].
            if let Some((value, slot, op)) = Self::compound_local_assign_parts(arr) {
                let opstr = compound::assign_symbol(op)?;
                let valstr = self.print_inline(value);
                return Some(format!(
                    "{}{} {} {}",
                    prefix,
                    self.slot_name_display(slot),
                    opstr,
                    valstr
                ));
            }
            if let Some(elements) = self.extract_list_elements(arr.inst, &arr.subs) {
                return Some(maybe!(
                    self.opt.flatten_array_list,
                    format!("{}[{}]", prefix, elements.join(", ")),
                    {
                        let args = elements.join(", ");
                        let mut buf = format!("{}list {{", prefix);
                        if !args.is_empty() {
                            buf.push(' ');
                            buf.push_str(&args);
                            buf.push(' ');
                        }
                        buf.push('}');
                        buf
                    }
                ));
            }
            if let Some(elements) = self.extract_args_elements(arr.inst, &arr.subs) {
                // the composite literal `tuple { .. }` is
                // the one source form; recompiling rebuilds the same
                // PACKTUPLE array byte-identically.
                let args = elements.join(", ");
                let mut buf = format!("{}tuple {{", prefix);
                if !args.is_empty() {
                    buf.push(' ');
                    buf.push_str(&args);
                    buf.push(' ');
                }
                buf.push('}');
                return Some(buf);
            }
            if let Some(pairs) = self.extract_map_elements(arr.inst, &arr.subs) {
                let inner = pairs
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k, v))
                    .collect::<Vec<_>>()
                    .join(", ");
                return Some(maybe!(
                    inner.is_empty(),
                    format!("{}map {{}}", prefix),
                    format!("{}map {{{}}}", prefix, inner)
                ));
            }
            if let Some(last) = arr.subs.last() {
                let code: Bytecode =
                    Bytecode::try_from_u8(last.bytecode()).expect("valid IR opcode");
                if matches!(code, LOG1 | LOG2 | LOG3 | LOG4) {
                    let args: Vec<String> = arr.subs[0..arr.subs.len() - 1]
                        .iter()
                        .map(|s| self.print_inline(&**s))
                        .collect();
                    return Some(format!("{}log({})", prefix, args.join(", ")));
                }
            }
        }
        let mut buf = helper.block_prefix(arr);
        if helper.should_trim_root_block(arr) {
            let (body_start_idx, param_line) = helper.prepare_root_block(arr);
            let frame = helper.sparse_frame(arr, body_start_idx);
            let has_body =
                frame.is_some() || param_line.is_some() || body_start_idx < arr.subs.len();
            if !has_body && self.opt.declarations.parameters.is_some() {
                return Some(buf);
            }
            if has_body {
                // Top-level fitsh has no wrapper braces: the irblock is a
                // serialization artifact, so root statements print at indent 0
                // and no separator newline is added under the `lib ...` prelude.
                let mut item = self.with_tab(0);
                if !buf.is_empty() {
                    buf.push('\n');
                }
                item.opt.pin_named_slots = frame.is_some();
                let mut previous = None;
                if let Some(SparseFrame::Reserved(alloc)) = frame {
                    if item.opt.declarations.parameters.is_some() && alloc.para > 0 {
                        // With a prelude injected before this text, local_alloc
                        // would survive as an extra runtime instruction.
                        let mut index = 0;
                        let name = loop {
                            let name = format!("_ir_frame_{index}");
                            if !item.opt.declarations.contains_name(&name)
                                && !item.opt.map.is_some_and(|m| m.contains_name(&name))
                            {
                                break name;
                            }
                            index += 1;
                        };
                        buf.push_str(&format!("var {name} ${}", alloc.para - 1));
                    } else {
                        buf.push_str(&item.format_param1(alloc));
                        // A printed local_alloc can absorb a leading list
                        // just like a call in the original statement list.
                        previous = arr.subs[..body_start_idx].last().map(Box::as_ref);
                    }
                    buf.push('\n');
                }
                if let Some(line) = param_line {
                    buf.push_str(&line);
                    buf.push('\n');
                    previous = None;
                } else {
                    // Without `param { ... }` (root trimmed, param-unpack not), decompiled SourceMap
                    // names would be unbound; pre-mark param slots so later PUTs keep statement form.
                    let is_file_level_irblock = self.opt.tab == 0 && arr.inst == IRBLOCK;
                    if is_file_level_irblock && self.opt.map.is_some() {
                        // alloc could be at index 0 or 1
                        let mut alloc_index: Option<usize> = None;
                        for (i, s) in arr.subs.iter().enumerate().take(2) {
                            if s.bytecode() == ALLOC as u8 {
                                alloc_index = Some(i);
                                break;
                            }
                        }
                        let param_idx = alloc_index.map(|ai| ai + 1).unwrap_or(0);
                        if let Some(names) = helper.infer_param_names(arr, param_idx) {
                            for (i, _name) in names.iter().enumerate() {
                                self.opt.mark_slot_put(i as u8);
                            }
                        }
                    }
                }
                for a in &arr.subs[body_start_idx..] {
                    // An entry guard is regenerated by the signature. It
                    // contributes no statement or separator to the body.
                    let text = item.print(&**a);
                    if text.is_empty() {
                        continue;
                    }
                    Self::push_statement(&mut buf, previous, &text);
                    previous = Some(&**a);
                }
                if buf.ends_with('\n') {
                    buf.pop();
                }
                return Some(buf);
            }
        }

        // When `trim_param_unpack == false` we must NEVER emit `param { ... }` (decompile->recompile
        // must stay closed): keep the raw `UNPACK(ROLL0,P0)` in output and only pre-mark slots.
        let is_file_level_irblock = self.opt.tab == 0 && arr.inst == IRBLOCK;
        // If `trim_param_unpack=true`, we may rewrite the canonical UNPACK node into `param { ... }`.
        // If `trim_param_unpack=false`, we must never emit `param { ... }`.
        let (param_rewrite_idx, param_rewrite_line) =
            if is_file_level_irblock && self.opt.trim_param_unpack {
                // alloc could be at index 0 or 1 (depending on placeholder insertion patterns)
                let mut alloc_index: Option<usize> = None;
                for (i, s) in arr.subs.iter().enumerate().take(2) {
                    if s.bytecode() == ALLOC as u8 {
                        alloc_index = Some(i);
                        break;
                    }
                }
                let idx = alloc_index.map(|ai| ai + 1).unwrap_or(0);
                // Mark param slots so later PUTs don't print as `var ...`.
                if let Some(names) = helper.infer_param_names(arr, idx) {
                    for i in 0..names.len() as u8 {
                        self.opt.mark_slot_put(i);
                    }
                }
                (Some(idx), helper.try_build_param_line(arr, idx))
            } else {
                (None, None)
            };

        let file_level_param_names = if is_file_level_irblock && !self.opt.trim_param_unpack {
            self.opt
                .map
                .and_then(|m| m.param_names().cloned())
                .filter(|n| !n.is_empty())
        } else {
            None
        };

        buf.push('{');
        if !arr.subs.is_empty() {
            buf.push('\n');

            if let Some(names) = file_level_param_names {
                for (i, _name) in names.iter().enumerate() {
                    self.opt.mark_slot_put(i as u8);
                }
            }

            let mut item = self.child();
            if let Some(exit) = self.result_exit
                && matches!(arr.inst, IRBLOCK | IRBLOCKR)
            {
                item.result_exit = Some(exit.nested());
                if let Some(value) = exit.early_value(arr) {
                    let value = item.print_inline(value);
                    return Some(format!("{prefix}{{ ir_leave({}, {value}) }}", exit.depth));
                }
            }

            // A result written on an early exit is read *after* the block
            // it leaves. A declaration at that first PUT would disappear
            // with the exiting branch, along with its inferred type.
            if arr.inst == IRBLOCKR
                && let [body, result] = arr.subs.as_slice()
                && let Some(block) = body.as_array()
                && block.inst == IRBLOCK
                && let Some(get) = result.as_param1()
                && get.inst == GET
            {
                let slot = get.para;
                let exit = ResultExit { slot, depth: 0 };
                let mut shape = ExitShape::default();
                exit.inspect(body, &mut shape);
                if shape.writes {
                    if shape.overlaps
                        && !shape.other_exit
                        && block
                            .subs
                            .last()
                            .is_some_and(|tail| exit.written_value(tail).is_some())
                    {
                        // This slot still holds a typed local or a temporary
                        // while a return expression is evaluated. Carry its
                        // value out of that scope, then write the original
                        // slot once. Neither block depth nor frame size grows.
                        self.opt.suppress_slot_name(slot);
                        self.opt.mark_slot_put(slot);
                        let mut inner = item.clone();
                        inner.result_exit = Some(exit);
                        let block = inner.format_array_block(block)?;
                        let indent = item.line_prefix();
                        let result = item.print(&**result);
                        return Some(format!(
                            "{prefix}({{\n{indent}${slot} = ({})\n{result}\n{prefix}}})",
                            block.trim()
                        ));
                    }
                    if self.opt.mark_slot_put(slot) {
                        self.opt.suppress_slot_name(slot);
                        buf.push_str(&item.line_prefix());
                        buf.push_str(&format!("var ${slot} ${slot}\n"));
                    }
                }
            }
            let mut previous = None;
            for (i, a) in arr.subs.iter().enumerate() {
                if let (Some(pidx), Some(line)) = (param_rewrite_idx, &param_rewrite_line)
                    && i == pidx
                {
                    buf.push_str(line);
                    buf.push('\n');
                    continue;
                }
                let node = if i + 1 == arr.subs.len()
                    && let Some(exit) = self.result_exit
                    && exit.depth == 0
                {
                    exit.written_value(a)?
                } else {
                    &**a
                };
                Self::push_statement(&mut buf, previous, &item.print(node));
                previous = Some(node);
            }
            buf.push_str(&self.opt.indent.repeat(self.opt.tab));
        }
        buf.push('}');
        // A value block containing an inline exit may be followed by another
        // operand. Parentheses keep the parser from reading it as a statement
        // block. The same spelling in a string only adds redundant grouping.
        Some(maybe!(
            arr.inst == IRBLOCKR && (!self.opt.inline_mode || buf.contains("ir_leave(")),
            format!("({})", buf),
            buf
        ))
    }

    /// Unified user-call rendering. Every user-call opcode decodes to one
    /// `CallSpec` here (single decode point — the opcode layer, not the text
    /// layer, owns the generic-vs-short-opcode distinction); `short` then
    /// picks the source-level sugar family when the (target, effect) combo
    /// has one, else the universal `call {effect} {target}.{sig}` form.
    fn render_call_spec(&self, call: CallSpec, args: &str, short: bool) -> String {
        match call {
            CallSpec::Splice { lib, selector } => {
                // Splice sugar `codecall Target.f` parses with an implicit-nil
                // argv, so an empty (trimmed) arg list drops the parentheses.
                let target = self
                    .resolve_lib_name(lib)
                    .unwrap_or_else(|| format!("ext({})", lib));
                maybe!(
                    args.is_empty(),
                    format!("codecall {}.{}", target, self.format_func_sig(&selector)),
                    format!(
                        "codecall {}.{}({})",
                        target,
                        self.format_func_sig(&selector),
                        args
                    )
                )
            }
            CallSpec::Invoke {
                target,
                effect,
                selector,
            } => {
                // `Name.f(args)` parses as an expression in any context
                // (identifier receiver, see call.rs), so the alias sugar is
                // context-independent; only alias resolution gates it.
                if let (CallTarget::Ext(idx), EffectMode::Edit) = (target, effect)
                    && let Some(name) = self.resolve_lib_name(idx)
                {
                    return format!("{}.{}({})", name, self.format_func_sig(&selector), args);
                }
                if short
                    && let Some(body) = self.render_invoke_short(target, effect, &selector, args)
                {
                    return body;
                }
                format!(
                    "call {} {}.{}({})",
                    self.format_call_effect(effect),
                    self.format_call_target_ref(target),
                    self.format_func_sig(&selector),
                    args
                )
            }
        }
    }

    /// Source-level sugar for the (target, effect) combos that have one in
    /// statement position. Fallbacks stay reparseable: `ext(N).f` = ext edit,
    /// `ext(N):f` = ext view, `ext(N)::f` = use pure, bare `N::` in the
    /// `calluseview` keyword form (a `use(N)::` receiver is not grammar).
    /// Combos without sugar (upper, this/super view+pure, ext pure, use edit)
    /// only ever ride the generic CALL opcode and return None.
    fn render_invoke_short(
        &self,
        target: CallTarget,
        effect: EffectMode,
        selector: &FnSign,
        args: &str,
    ) -> Option<String> {
        let sig = self.format_func_sig(selector);
        Some(match (target, effect) {
            (CallTarget::Ext(idx), EffectMode::Edit) => format!(
                "{}.{}({})",
                self.resolve_lib_name(idx)
                    .unwrap_or_else(|| format!("ext({})", idx)),
                sig,
                args
            ),
            (CallTarget::Ext(idx), EffectMode::View) => format!(
                "{}:{}({})",
                self.resolve_lib_name(idx)
                    .unwrap_or_else(|| format!("ext({})", idx)),
                sig,
                args
            ),
            (CallTarget::Use(idx), EffectMode::View) => format!(
                "calluseview {}::{}({})",
                self.resolve_lib_name(idx)
                    .unwrap_or_else(|| idx.to_string()),
                sig,
                args
            ),
            (CallTarget::Use(idx), EffectMode::Pure) => format!(
                "{}::{}({})",
                self.resolve_lib_name(idx)
                    .unwrap_or_else(|| format!("ext({})", idx)),
                sig,
                args
            ),
            (CallTarget::This, EffectMode::Edit) => format!("this.{}({})", sig, args),
            (CallTarget::Self_, EffectMode::Edit) => format!("self.{}({})", sig, args),
            (CallTarget::Super, EffectMode::Edit) => format!("super.{}({})", sig, args),
            (CallTarget::Self_, EffectMode::View) => format!("self:{}({})", sig, args),
            (CallTarget::Self_, EffectMode::Pure) => format!("self::{}({})", sig, args),
            _ => return None,
        })
    }

    fn format_call_instruction(&self, node: &IR<X>, code: Bytecode) -> Option<String> {
        use Bytecode::*;
        let pss = node.as_params_single()?;
        if !matches!(
            code,
            CODE_CALL
                | CALL
                | CALLEXT
                | CALLEXTVIEW
                | CALLUSEVIEW
                | CALLUSEPURE
                | CALLTHIS
                | CALLSELF
                | CALLSUPER
                | CALLSELFVIEW
                | CALLSELFPURE
        ) {
            return None;
        }
        let pre = self.line_prefix();
        let call = decode_user_call_site(code, &pss.para).ok()?;
        // PNIL may be a real argument, and PACKTUPLE may be the one tuple
        // the callee expects. Preserve both when the declaration requires
        // one argument. Other packed forms retain their canonical spelling.
        let single = self
            .opt
            .declarations
            .call_arity
            .and_then(|lookup| lookup(call))
            .map_or_else(
                || self.opt.map.is_some_and(|map| map.has_single_arg(call)),
                |arity| arity == 1,
            );
        let args = if single {
            self.print_inline(&pss.subx)
        } else {
            self.build_call_args(&pss.subx, false, None)
        };
        let short = self.opt.call_short_syntax && self.opt.context == PrintContext::Stmt;
        let body = self.render_call_spec(call, &args, short);
        Some(format!("{}{}", pre, body))
    }

    fn format_opty_double(&self, code: Bytecode, node: &IR<X>) -> Option<String> {
        if OpTy::from_bytecode(code).is_err() {
            return None;
        }
        let d = node.as_double()?;
        let sg = match OpTy::from_bytecode(d.inst) {
            Ok(t) => t.symbol(),
            Err(_) => return None,
        };
        let res = self.print_subx_suby_op(d, sg);
        Some(format!("{}{}", self.line_prefix(), res))
    }

    fn format_unary_triple(&self, node: &IR<X>) -> Option<String> {
        use Bytecode::*;
        if let Some(s) = node.as_single() {
            let pre = self.line_prefix();
            match s.inst {
                TNIL | TLIST | TMAP => {
                    let substr = self.format_is_target(&*s.subx);
                    return Some(match s.inst {
                        TNIL => format!("{}{} is nil", pre, substr),
                        TLIST => format!("{}{} is list", pre, substr),
                        TMAP => format!("{}{} is map", pre, substr),
                        _ => unreachable!(),
                    });
                }
                CU8 | CU16 | CU32 | CU64 | CU128 | CBYTES | RET | ERR | AST => {
                    let substr = self.print_inline(&s.subx);
                    // An identifier or a literal already carrying a width
                    // cannot take another suffix. Keep the explicit cast.
                    let literal = self
                        .literal_from_node(&s.subx)
                        .filter(|literal| literal.text == substr);
                    let operand = maybe!(
                        self.needs_postfix_lhs_wrap(&*s.subx),
                        {
                            let t = substr.trim();
                            maybe!(Self::is_grouped(t), substr.clone(), format!("({})", substr))
                        },
                        substr.clone()
                    );
                    return Some(match s.inst {
                        CU8 | CU16 | CU32 | CU64 | CU128 => {
                            let target = Self::integer_cast(s.inst)?;
                            let target_bits = target.uint_bits()?;
                            // The frontend rejects an out-of-range literal
                            // cast while a named input must fault at runtime.
                            if self.can_bind_literals()
                                && let Some((base, casts)) = self.bare_uint(node)
                                && ir_literal_value(node, &self.policy)
                                    .ok()
                                    .flatten()
                                    .is_none()
                            {
                                return Some(format!(
                                    "{pre}{}",
                                    self.runtime_literal(base, &casts)
                                ));
                            }
                            // A suffix rejects a narrowing overflow at parse
                            // time and elides the natural wide encoding's cast.
                            // Both cases require an explicit runtime cast.
                            let suffix = self.opt.simplify_numeric_as_suffix
                                && s.subx.opcode() != Some(s.inst)
                                && literal
                                    .as_ref()
                                    .and_then(|l| l.ty?.uint_bits())
                                    .is_some_and(|bits| bits <= target_bits);
                            let separator = if suffix { "" } else { " as " };
                            format!("{pre}{operand}{separator}{}", target.name())
                        }
                        CBYTES => format!("{}{} as bytes", pre, operand),
                        RET | ERR | AST => {
                            let meta = s.inst.metadata();
                            format!("{}{} {}", pre, meta.intro, substr)
                        }
                        _ => unreachable!(),
                    });
                }
                NOT => {
                    let mut substr = self.print_inline(&*s.subx);
                    if let Some((target, ty)) = self.format_is_components(&*s.subx) {
                        return Some(format!("{}{} is not {}", pre, target, ty));
                    }

                    // `!` has the highest fitsh precedence (`OpTy::NOT`), so a lower-precedence
                    // operand must be parenthesized to preserve semantics.
                    let need_wrap = {
                        let lv = s.subx.level();
                        (lv > 0 && lv < OpTy::NOT.level()) || Self::is_choose_node(&*s.subx)
                    };
                    if need_wrap {
                        let t = substr.trim();
                        if !Self::is_grouped(t) {
                            substr = format!("({})", substr);
                        }
                    }

                    // A `!` directly followed by the operand's leading `!`
                    // (nested NOT) would fuse into an unknown `!!` symbol in
                    // the tokenizer's greedy symbol run; keep one space there.
                    let sep = if substr.starts_with('!') { " " } else { "" };
                    return Some(format!("{}!{}{}", pre, sep, substr));
                }
                _ => {
                    let meta = s.inst.metadata();
                    let argv = maybe!(meta.input == 0, String::new(), self.print_inline(&*s.subx));
                    return Some(format!("{}{}({})", pre, meta.intro, argv));
                }
            }
        }
        if let Some(d) = node.as_double() {
            if d.inst == REQ {
                return Some(format!(
                    "{}require {}, {}",
                    self.line_prefix(),
                    self.print_inline(&*d.subx),
                    self.print_inline(&*d.suby)
                ));
            }
            if d.inst == ITEMGET {
                // `ITEMGET` is an expression: print the receiver inline (`print_sub()` would inject
                // newlines and break parsing), and keep receiver precedence (`(a + b)[0]` not `a + b[0]`).
                let mut subxstr = self.print_inline(&*d.subx);
                if self.needs_postfix_lhs_wrap(&*d.subx) {
                    let t = subxstr.trim();
                    if !Self::is_grouped(t) {
                        subxstr = format!("({})", t);
                    }
                }
                let subystr = self.print_inline(&*d.suby);
                return Some(format!("{}{}[{}]", self.line_prefix(), subxstr, subystr));
            }
            if d.inst == IRWHILE {
                let subxstr = self.print_inline(&*d.subx);
                let subystr = self.print_inner(&*d.suby);
                let body = self.ensure_braced_block(&subystr);
                return Some(format!("{}while {} {}", self.line_prefix(), subxstr, body));
            }
        }
        if let Some(t) = node.as_triple() {
            if t.inst == ITEMSET {
                // Canonical source form is the assignment statement `l[i] = v`;
                // recompiling rebuilds the same ITEMSET triple (`l[i] = v` and
                // `item_set(l, i, v)` are one instruction).
                let mut subxstr = self.print_inline(&*t.subx);
                if self.needs_postfix_lhs_wrap(&*t.subx) {
                    let tstr = subxstr.trim();
                    if !Self::is_grouped(tstr) {
                        subxstr = format!("({})", tstr);
                    }
                }
                let subystr = self.print_inline(&*t.suby);
                let subzstr = self.print_inline(&*t.subz);
                return Some(format!(
                    "{}{}[{}] = {}",
                    self.line_prefix(),
                    subxstr,
                    subystr,
                    subzstr
                ));
            }
            if t.inst == Bytecode::CHOOSE {
                // Canonical source form is `cond ? yes : no` (same IR as choose()).
                let mut cond = self.print_inline(&*t.subx);
                let mut yes = self.print_inline(&*t.suby);
                let no = self.print_inline(&*t.subz);
                if Self::is_choose_node(&*t.subx)
                    || Self::is_item_set_node(&*t.subx)
                    || Self::is_compound_item_assign_node(&*t.subx)
                {
                    cond = Self::wrap_printed_expr(cond);
                }
                if Self::ternary_true_branch_needs_wrap(&*t.suby, &yes) {
                    yes = Self::wrap_printed_expr(yes);
                }
                return Some(format!("{}{} ? {} : {}", self.line_prefix(), cond, yes, no));
            }
            if t.inst == IRIF || t.inst == IRIFR {
                let subxstr = self.print_inline(&*t.subx);
                let subystr = self.print_inner(&*t.suby);
                let body = self.ensure_braced_block(&subystr);
                let mut buf = format!("{}if {} {}", self.line_prefix(), subxstr, body);
                if t.subz.bytecode() != Bytecode::NOP as u8 {
                    let subzstr = self.print_inner(&*t.subz);
                    let elsebody = self.ensure_else_body(&subzstr);
                    buf.push_str(&format!(" else {}", elsebody));
                }
                return Some(maybe!(
                    t.inst == IRIFR && !self.opt.inline_mode,
                    {
                        let inner = buf.strip_prefix(&self.line_prefix()).unwrap_or(&buf);
                        format!("{}({})", self.line_prefix(), inner)
                    },
                    buf
                ));
            }
        }
        None
    }

    fn integer_cast(inst: Bytecode) -> Option<ValueTy> {
        use Bytecode::*;
        match inst {
            CU8 => Some(ValueTy::U8),
            CU16 => Some(ValueTy::U16),
            CU32 => Some(ValueTy::U32),
            CU64 => Some(ValueTy::U64),
            CU128 => Some(ValueTy::U128),
            _ => None,
        }
    }

    /// Find the literal token underneath an unsigned cast chain. A named
    /// input already prevents the parser from folding the expression.
    fn bare_uint<'n>(&self, mut node: &'n IR<X>) -> Option<(&'n IR<X>, Vec<ValueTy>)> {
        use Bytecode::*;
        let mut casts = Vec::new();
        loop {
            if self.source_constant_name(node).is_some() {
                return None;
            }
            match node.opcode()? {
                P0 | P1 | P2 | P3 | PU8 | PU16 => return Some((node, casts)),
                PBUF | PBUFL | PNBUF | PTRUE | PFALSE if !casts.is_empty() => {
                    return Some((node, casts));
                }
                inst => {
                    casts.push(Self::integer_cast(inst)?);
                    node = &node.as_single()?.subx;
                }
            }
        }
    }

    fn can_bind_literals(&self) -> bool {
        self.opt.recover_literals && *self.opt.print_depth.borrow() > 0
    }

    fn runtime_literal(&self, base: &IR<X>, casts: &[ValueTy]) -> String {
        // A const declaration can elide same-width conversions. Bind
        // only the base and replay the original casts on the expression.
        let mut text = self.print_inline(base);
        if !self
            .opt
            .map
            .is_some_and(|m| m.get_const_value(&text).is_some())
        {
            text = self.opt.preserve_literal(&text);
        }
        for ty in casts.iter().rev() {
            text.push_str(" as ");
            text.push_str(ty.name());
        }
        text
    }

    fn can_use_numeric_suffix(literal: Option<&RecoveredLiteral>) -> bool {
        literal
            .and_then(|lit| lit.ty)
            .is_some_and(|ty| ty.is_uint())
    }

    fn literal_from_node(&self, node: &IR<X>) -> Option<RecoveredLiteral> {
        // Recovering the whole cast would swallow a named operand.
        if !self.opt.recover_literals
            || node
                .as_single()
                .is_some_and(|s| self.source_constant_name(&s.subx).is_some())
        {
            return None;
        }
        let ir = crate::lang::ir_recovered_literal(node, &self.policy)?;
        Some(RecoveredLiteral {
            text: ir.text,
            ty: ir.ty,
        })
    }

    fn source_constants(&self, root: &PrintTarget<'_, X>) -> Option<Rc<ConstantNames<X>>> {
        let map = self.opt.map?;
        if !self.opt.recover_literals || map.origins().is_empty() {
            return None;
        }
        let body = match root {
            PrintTarget::Block(b) => *b,
            PrintTarget::Node(n) => n.as_array()?,
        };
        let constants = X::source_constants(body, map);
        if constants.is_empty() {
            return None;
        }
        Some(Rc::new(
            constants
                .into_iter()
                .map(|(node, name)| (std::ptr::from_ref(node), name.clone()))
                .collect(),
        ))
    }

    fn source_constant_name(&self, node: &IR<X>) -> Option<&str> {
        self.constants
            .as_ref()?
            .get(&std::ptr::from_ref(node))
            .map(AsRef::as_ref)
    }

    fn source_constant(&self, node: &IR<X>) -> Option<String> {
        Some(self.constant_reference(self.source_constant_name(node)?, node))
    }

    /// Literal text with the sourcemap const name substituted when one is
    /// bound to that exact value. Shared by the inline path and the
    /// RET/ERR/AST statement arm so a const renders uniformly (`return MAX`,
    /// not `return 100` next to `let y = MAX`).
    fn const_substituted_text(&self, text: &str) -> String {
        if let Some(map) = self.opt.map
            && !(X::REBUILDS_LOCALS && map.origin_tree_len().is_some())
            && let Some(name) = map.get_const_name(text)
        {
            if !self.opt.is_const_printed(name)
                && !self
                    .opt
                    .declarations
                    .external_names
                    .contains(&name.as_str())
            {
                self.opt.add_pending_const(name.clone(), text.to_owned());
            }
            return name.clone();
        }
        text.to_owned()
    }

    /// Source nodes have a known binding even when two names have equal values.
    /// Format its initializer independently so the name cannot refer to itself.
    pub fn constant_reference(&self, name: &str, node: &IR<X>) -> String {
        if self.opt.declarations.external_names.contains(&name) {
            return escape_ident_name(name);
        }
        let mut init = self.clone();
        init.opt.map = None;
        init.constants = None;
        let value = init.print_inline(node);
        if !self.opt.recover_literals && self.opt.map.is_none() {
            return value;
        }
        let name = escape_ident_name(name);
        self.opt.add_pending_const(name.clone(), value);
        name
    }

    fn resolve_type_check_name(&self, ty: u8) -> Option<&'static str> {
        match ValueTy::build(ty) {
            Ok(vt) => Some(vt.name()),
            Err(_) => None,
        }
    }

    fn format_is_target(&self, node: &IR<X>) -> String {
        let substr = self.print_inline(node);
        if node.as_ext().is_some_and(PrintExtension::parenthesized) {
            return substr;
        }
        let need_wrap = self.needs_postfix_lhs_wrap(node);
        if !need_wrap {
            return substr;
        }
        let t = substr.trim();
        maybe!(Self::is_grouped(t), substr, format!("({})", substr))
    }

    fn needs_postfix_lhs_wrap(&self, node: &IR<X>) -> bool {
        node.level() > 0
            || node
                .as_single()
                .is_some_and(|inner| inner.inst == Bytecode::NOT)
            || Self::is_choose_node(node)
            || Self::is_item_set_node(node)
            || Self::is_compound_item_assign_node(node)
    }

    fn is_choose_node(node: &IR<X>) -> bool {
        node.as_triple().is_some_and(|t| t.inst == Bytecode::CHOOSE)
    }

    /// An unwrapped ITEMSET is an assignment: as a binary operand or postfix
    /// receiver its printed `lhs[idx] = rhs` form must be parenthesized, or
    /// the `= rhs` tail would be absorbed by the surrounding expression.
    fn is_item_set_node(node: &IR<X>) -> bool {
        node.as_triple()
            .is_some_and(|t| t.inst == Bytecode::ITEMSET)
    }

    /// Recognize the stack-only compound item assignment emitted by
    /// `assign_item`: `IRLIST[value, receiver, index, IRNodeBytecodes, POP]`
    /// whose raw payload is exactly `DUPN 2; ITEMGET; ROLL 3; op; ITEMSET`
    /// (7 bytes) with `op` in ADD/SUB/MUL/DIV, and whose trailing terminator is
    /// a no-retval `POP` leaf discarding the container the write leaves. The
    /// form is a statement (no return value), like the local `XOP` path.
    ///
    /// Returns `(value, receiver, index, op)`.
    fn compound_item_assign_parts(
        arr: &IRNodeArray<X>,
    ) -> Option<(&IR<X>, &IR<X>, &IR<X>, Bytecode)> {
        if arr.inst != Bytecode::IRLIST || arr.subs.len() != 5 {
            return None;
        }
        let raw = arr.subs[3].as_bytecodes()?;
        let op = compound::item_compound_op(&raw.codes)?;
        let discard = arr.subs[4].as_leaf()?;
        if discard.inst != Bytecode::POP {
            return None;
        }
        Some((&*arr.subs[0], &*arr.subs[1], &*arr.subs[2], op))
    }

    fn is_compound_item_assign_node(node: &IR<X>) -> bool {
        node.as_array()
            .and_then(Self::compound_item_assign_parts)
            .is_some()
    }

    /// Recognize the local compound assignment fallback used when the slot has
    /// no `XOP` encoding (idx >= 64): `IRLIST[value, IRNodeBytecodes]` whose
    /// raw payload is exactly `GET idx; SWAP; op; PUT idx` (6 bytes) with `op`
    /// in ADD/SUB/MUL/DIV. Returns `(value, slot_idx, op)`.
    fn compound_local_assign_parts(arr: &IRNodeArray<X>) -> Option<(&IR<X>, u8, Bytecode)> {
        if arr.inst != Bytecode::IRLIST || arr.subs.len() != 2 {
            return None;
        }
        let raw = arr.subs[1].as_bytecodes()?;
        let (slot, op) = compound::local_compound_parts(&raw.codes)?;
        Some((&*arr.subs[0], slot, op))
    }

    fn wrap_printed_expr(s: String) -> String {
        let t = s.trim();
        if Self::is_grouped(t) {
            s
        } else {
            format!("({})", t)
        }
    }

    fn ternary_true_branch_needs_wrap(node: &IR<X>, printed: &str) -> bool {
        if node.as_ext().is_some_and(PrintExtension::parenthesized) {
            return false;
        }
        let t = printed.trim();
        if Self::is_grouped(t) {
            return false;
        }
        // View/ext `id:sel` calls would steal the ternary colon; nested `?:`
        // is parenthesized so recompile stays stable.
        printed.contains(':')
    }

    fn format_is_components(&self, node: &IR<X>) -> Option<(String, String)> {
        use Bytecode::*;
        if let Some(inner) = node.as_single() {
            let target = self.format_is_target(&*inner.subx);
            return match inner.inst {
                TNIL => Some((target, "nil".to_string())),
                TLIST => Some((target, "list".to_string())),
                TMAP => Some((target, "map".to_string())),
                _ => None,
            };
        }
        if let Some(inner) = node.as_param1_single()
            && inner.inst == TIS
        {
            let target = self.format_is_target(&*inner.subx);
            if let Some(name) = self.resolve_type_check_name(inner.para) {
                return Some((target, name.to_string()));
            } else {
                return Some((target, format!("{}", inner.para)));
            }
        }
        None
    }

    fn print_param1_single(&self, node: &IRNodeParam1Single<X>) -> String {
        use Bytecode::*;
        let pre = self.opt.indent.repeat(self.opt.tab);
        let meta = node.inst.metadata();
        let body = match node.inst {
            TIS => {
                let substr = self.format_is_target(&*node.subx);
                match self.resolve_type_check_name(node.para) {
                    Some(name) => format!("{} is {}", substr, name),
                    None => format!("type_id({}) == {}", substr, node.para),
                }
            }
            CTO => {
                let substr = self.print_inline(&*node.subx);
                let operand = maybe!(
                    self.needs_postfix_lhs_wrap(&*node.subx),
                    {
                        let t = substr.trim();
                        maybe!(Self::is_grouped(t), substr.clone(), format!("({})", substr))
                    },
                    substr.clone()
                );
                match ValueTy::build(node.para) {
                    Ok(ValueTy::Bool) => format!("{} as bool", operand),
                    Ok(ValueTy::Address) => {
                        let literal_casts_to_address =
                            crate::lang::ir_literal_value(&*node.subx, &self.policy)
                                .ok()
                                .flatten()
                                .is_some_and(|mut value| value.cast_addr(&self.policy).is_ok());
                        maybe!(
                            literal_casts_to_address,
                            format!("{} as address", operand),
                            format!("{}({}, {})", meta.intro, node.para, substr)
                        )
                    }
                    Ok(
                        ValueTy::U8
                        | ValueTy::U16
                        | ValueTy::U32
                        | ValueTy::U64
                        | ValueTy::U128
                        | ValueTy::Bytes,
                    ) => format!("{}({}, {})", meta.intro, node.para, substr),
                    _ => format!("{}({}, {})", meta.intro, node.para, substr),
                }
            }
            PUT => {
                let substr = self.print_inline(&*node.subx);
                let local_type = node.subx.as_ext().and_then(PrintExtension::local_type);
                let is_first = self.opt.mark_slot_put(node.para);
                let target = maybe!(
                    is_first || local_type.is_some(),
                    {
                        let prefix = maybe!(
                            self.opt
                                .map
                                .map(|m| m.slot_is_var(node.para))
                                .unwrap_or(false),
                            "var",
                            maybe!(
                                self.opt
                                    .map
                                    .map(|m| m.slot_is_let(node.para))
                                    .unwrap_or(false),
                                "let",
                                "var"
                            )
                        );
                        let name = self.slot_name_display(node.para);
                        if self.opt.pin_named_slots && !name.starts_with('$') {
                            format!("{prefix} {name} ${}", node.para)
                        } else {
                            format!("{prefix} {name}")
                        }
                    },
                    self.slot_name_display(node.para)
                );
                if let Some(ty) = local_type {
                    format!("{target}: {ty} = {substr}")
                } else {
                    format!("{target} = {substr}")
                }
            }
            XOP => self.format_local_param(node, local_operand_param_parse),
            XLG => self.format_local_param(node, local_logic_param_parse),
            ACTENV | ACTVIEW | ACTION => self.format_action_call(node),
            NTCTL => {
                let expect = NativeCtl::argv_len(node.para);
                let argv = self.build_call_args(&*node.subx, true, expect);
                let Ok(ntfn) = NativeCtl::try_from_u8(node.para) else {
                    return format!("__unknown_native_ctl_{}({})", node.para, argv);
                };
                format!("{}({})", ntfn.name(), argv)
            }
            NTFUNC => {
                let Ok(ntfn) = NativeFunc::try_from_u8(node.para) else {
                    let expect = NativeFunc::argv_len(node.para);
                    let argv = self.build_call_args(&*node.subx, true, expect);
                    return format!("__unknown_native_func_{}({})", node.para, argv);
                };
                let argv = match ntfn.argv_pack_of() {
                    NativeArgvPack::Packed => {
                        // Packed: 0 Nil, 1 Raw, ≥2 Tuple. Never CAT-flatten a list literal.
                        match ntfn.argv_len_of() {
                            0 => String::new(),
                            1 => self.print_inline(&*node.subx),
                            n => {
                                if let Some(arr) = node.subx.as_array() {
                                    if let Some(elems) =
                                        self.extract_packed_call_elements(arr.inst, &arr.subs)
                                    {
                                        if elems.len() == n {
                                            self.format_call_args(&elems)
                                        } else {
                                            self.print_inline(&*node.subx)
                                        }
                                    } else {
                                        self.print_inline(&*node.subx)
                                    }
                                } else {
                                    self.print_inline(&*node.subx)
                                }
                            }
                        }
                    }
                    NativeArgvPack::Concat => {
                        self.build_call_args(&*node.subx, true, Some(ntfn.argv_len_of()))
                    }
                };
                format!("{}({})", ntfn.name(), argv)
            }
            NTENV => {
                let Ok(ntfn) = NativeEnv::try_from_u8(node.para) else {
                    return format!("__unknown_native_env_{}()", node.para);
                };
                format!("{}()", ntfn.name())
            }
            _ => {
                let substr = self.print_inline(&*node.subx);
                format!("{}({}, {})", meta.intro, node.para, substr)
            }
        };
        format!("{}{}", pre, body)
    }

    fn print_param2_single(&self, node: &IRNodeParam2Single<X>) -> String {
        let pre = self.opt.indent.repeat(self.opt.tab);
        let meta = node.inst.metadata();
        let substr = self.print_sub(&*node.subx);
        format!(
            "{}{}({}, {}, {})",
            pre, meta.intro, node.para[0], node.para[1], substr
        )
    }

    fn format_action_call(&self, node: &IRNodeParam1Single<X>) -> String {
        let kind = u16::from_be_bytes([node.inst as u8, node.para]);
        let binding = self.hosts.by_kind(kind);
        let argv = self.build_call_args(&*node.subx, true, binding.map(|b| b.source_arity));
        match binding {
            Some(b) => format!("{}({})", b.source_name, argv),
            None => format!("__unknown_action_{kind:04x}({argv})"),
        }
    }

    fn format_local_param<F>(&self, node: &IRNodeParam1Single<X>, parser: F) -> String
    where
        F: Fn(u8) -> (String, u8),
    {
        let substr = self.print_inline(&*node.subx);
        let (op_str, idx) = parser(node.para);
        let target = self.slot_name_display(idx);
        format!("{} {} {}", target, op_str, substr)
    }

    fn format_leaf(&self, leaf: &IRNodeLeaf) -> String {
        use Bytecode::*;
        let mut buf = self.opt.indent.repeat(self.opt.tab);
        let meta = leaf.inst.metadata();
        match leaf.inst {
            NOP => {}
            GET3 => buf.push_str(&self.slot_name_display(3)),
            GET2 => buf.push_str(&self.slot_name_display(2)),
            GET1 => buf.push_str(&self.slot_name_display(1)),
            GET0 => buf.push_str(&self.slot_name_display(0)),
            P3 => buf.push('3'),
            P2 => buf.push('2'),
            P1 => buf.push('1'),
            P0 => buf.push('0'),
            PTRUE => buf.push_str("true"),
            PFALSE => buf.push_str("false"),
            PNIL => buf.push_str("nil"),
            PNBUF => buf.push_str("\"\""),
            NEWLIST => buf.push_str("[]"),
            IRBREAK => buf.push_str("break"),
            IRCONTINUE => buf.push_str("continue"),
            ABT | END | RET | ERR | AST => buf.push_str(meta.intro),
            _ => {
                buf.push_str(meta.intro);
                buf.push_str("()");
            }
        };
        buf
    }

    fn format_param1(&self, node: &IRNodeParam1) -> String {
        use Bytecode::*;
        let mut buf = self.opt.indent.repeat(self.opt.tab);
        let meta = node.inst.metadata();
        match node.inst {
            PU8 => buf.push_str(&format!("{}", node.para)),
            // Named locals and $0..$3 compile to the compact GET0..GET3 opcodes.
            // Keep the immediate operand explicit for a byte-exact round trip.
            GET if node.para >= 4 => buf.push_str(&self.slot_name_display(node.para)),
            ACTENV => {
                let kind = u16::from_be_bytes([node.inst as u8, node.para]);
                match self.hosts.by_kind(kind) {
                    Some(b) => buf.push_str(&format!("{}()", b.source_name)),
                    None => buf.push_str(&format!("__unknown_action_{kind:04x}()")),
                }
            }
            NTCTL => {
                let Ok(ntfn) = NativeCtl::try_from_u8(node.para) else {
                    return format!(
                        "{}__unknown_native_ctl_{}()",
                        self.opt.indent.repeat(self.opt.tab),
                        node.para
                    );
                };
                buf.push_str(&format!("{}()", ntfn.name()));
            }
            NTENV => {
                let Ok(ntfn) = NativeEnv::try_from_u8(node.para) else {
                    return format!(
                        "{}__unknown_native_env_{}()",
                        self.opt.indent.repeat(self.opt.tab),
                        node.para
                    );
                };
                buf.push_str(&format!("{}()", ntfn.name()));
            }
            _ => {
                buf.push_str(&format!("{}({})", meta.intro, node.para));
            }
        };
        buf
    }

    fn format_param2(&self, node: &IRNodeParam2) -> String {
        use Bytecode::*;
        let mut buf = self.opt.indent.repeat(self.opt.tab);
        let meta = node.inst.metadata();
        match node.inst {
            PU16 => buf.push_str(&format!("{}", u16::from_be_bytes(node.para))),
            _ => {
                buf.push_str(&format!(
                    "{}({}, {})",
                    meta.intro, node.para[0], node.para[1]
                ));
            }
        };
        buf
    }

    fn format_data_bytes(&self, node: &IRNodeParams) -> String {
        if let Some(data) = crate::lang::decode_pbuf_params_borrow(node) {
            if self.opt.recover_literals
                && let Some(text) = crate::lang::ir_recover_quoted_bytes_literal(data)
            {
                return text;
            }
            return format!("0x{}", hex::encode(data));
        }
        format!("0x{}", hex::encode(&node.para))
    }

    fn format_params(&self, node: &IRNodeParams) -> String {
        use Bytecode::*;
        let mut buf = self.opt.indent.repeat(self.opt.tab);
        let meta = node.inst.metadata();
        let parastr = hex::encode(&node.para);
        match node.inst {
            PBUF | PBUFL => {
                buf.push_str(&self.format_data_bytes(node));
            }
            CODE_CALL => match decode_splice_body(&node.para) {
                Ok(CallSpec::Splice { lib, selector }) => buf.push_str(&format!(
                    "codecall {}.{}",
                    self.format_lib_chain_ref(lib),
                    self.format_func_sig(&selector)
                )),
                _ => buf.push_str(&format!("codecall 0x{}", hex::encode(&node.para))),
            },
            _ => {
                buf.push_str(&format!("{}(0x{})", meta.intro, parastr));
            }
        }
        buf
    }

    fn print_descriptive(&self, node: &IR<X>) -> String {
        if let Some(leaf) = node.as_leaf() {
            return self.format_leaf(leaf);
        }
        if let Some(bytecodes) = node.as_bytecodes() {
            let buf = self.opt.indent.repeat(self.opt.tab);
            let codes = match crate::rt::disassemble_bytecode_raw(&bytecodes.codes) {
                Ok(s) => s.trim_end().to_owned(),
                Err(_) => format!("0x{}", hex::encode(&bytecodes.codes)),
            };
            return format!("{}bytecode {{ {} }}", buf, codes);
        }
        if let Some(param1) = node.as_param1() {
            return self.format_param1(param1);
        }
        if let Some(param2) = node.as_param2() {
            return self.format_param2(param2);
        }
        if let Some(params) = node.as_params() {
            return self.format_params(params);
        }
        self.format_instruction_preview(node)
    }

    fn format_instruction_preview(&self, node: &IR<X>) -> String {
        let code: Bytecode = Bytecode::try_from_u8(node.bytecode()).expect("valid IR opcode");
        let meta = code.metadata();
        let prefix = self.opt.indent.repeat(self.opt.tab);
        if let Some(single) = node.as_single() {
            let child = self.print_inline(&*single.subx);
            return format!("{}{}({})", prefix, meta.intro, child);
        }
        if let Some(double) = node.as_double() {
            let subx = self.print_inline(&*double.subx);
            let suby = self.print_inline(&*double.suby);
            return format!("{}{}({}, {})", prefix, meta.intro, subx, suby);
        }
        if let Some(triple) = node.as_triple() {
            let subx = self.print_inline(&*triple.subx);
            let suby = self.print_inline(&*triple.suby);
            let subz = self.print_inline(&*triple.subz);
            return format!("{}{}({}, {}, {})", prefix, meta.intro, subx, suby, subz);
        }
        if let Some(quad) = node.as_quad() {
            let subx = self.print_inline(&*quad.subx);
            let suby = self.print_inline(&*quad.suby);
            let subz = self.print_inline(&*quad.subz);
            let subw = self.print_inline(&*quad.subw);
            return format!(
                "{}{}({}, {}, {}, {})",
                prefix, meta.intro, subx, suby, subz, subw
            );
        }
        if let Some(quint) = node.as_quint() {
            let suba = self.print_inline(&*quint.suba);
            let subb = self.print_inline(&*quint.subb);
            let subc = self.print_inline(&*quint.subc);
            let subd = self.print_inline(&*quint.subd);
            let sube = self.print_inline(&*quint.sube);
            return format!(
                "{}{}({}, {}, {}, {}, {})",
                prefix, meta.intro, suba, subb, subc, subd, sube
            );
        }
        format!("{}{}", prefix, meta.intro)
    }

    /// Main entry for descriptive printing.
    ///
    /// Session invariant: `print_inner` is infallible (returns `String`), so
    /// `end_print_session` always runs — no `?` early-exit can leave the
    /// session depth dangling.
    pub fn print<'n>(&self, source: impl Into<PrintTarget<'n, X>>) -> String
    where
        X: 'n,
    {
        let node = source.into();
        let is_root_session = self.opt.begin_print_session();
        if is_root_session {
            self.opt.reset_runtime_state();
            // Exactly one tab-0 IRBLOCK per root session may be trimmed: the
            // file-level root itself (see `take_root_trim_ticket`).
            self.opt.arm_root_trim_ticket();
        }

        // Emit file-level `lib ...` declarations once, at the top-level.
        // Do NOT rely on `tab == 0 && IRBLOCK` injection during block formatting, because
        // inline contexts may also print with `tab == 0`.
        let is_top_level = self.opt.tab == 0;
        let is_file_level_irblock = is_top_level
            && match node {
                PrintTarget::Block(arr) => arr.inst == Bytecode::IRBLOCK,
                PrintTarget::Node(n) => n
                    .as_array()
                    .is_some_and(|arr| arr.inst == Bytecode::IRBLOCK),
            };

        let prelude = if self.opt.emit_lib_prelude && is_file_level_irblock {
            if let Some(map) = self.opt.map {
                let mut prefix = String::new();
                for (idx, info) in map.lib_entries() {
                    if self
                        .opt
                        .declarations
                        .external_names
                        .contains(&info.name.as_str())
                    {
                        continue;
                    }
                    let line = match &info.address {
                        Some(addr) => {
                            format!("lib {} = {}: {}\n", info.name, idx, addr.to_readable())
                        }
                        None => format!("lib {} = {}\n", info.name, idx),
                    };
                    prefix.push_str(&line);
                }
                prefix
            } else {
                String::new()
            }
        } else {
            String::new()
        };

        let mut root;
        let formatter = if is_root_session && let Some(names) = self.source_constants(&node) {
            root = self.clone();
            root.constants = Some(names);
            &root
        } else {
            self
        };
        let res = match node {
            PrintTarget::Block(arr) => formatter.format_array_block(arr).unwrap_or_default(),
            PrintTarget::Node(n) => formatter.print_inner(n),
        };

        // Emit source-map-derived `const ...` definitions only at file-level.
        // Nested `print()` calls are used to render block items with indentation;
        // draining and emitting `const` there would change scoping/ordering and may
        // break roundtrip semantics.
        let out = if is_top_level && is_root_session {
            let pending = self.opt.take_pending_consts();
            if !pending.is_empty() {
                let mut defs = String::new();
                let prefix = self.line_prefix();
                for (name, value) in pending {
                    if self.opt.mark_const_printed(name.clone()) {
                        // A declaration accepts one literal token. Keep a
                        // second width in the annotation, as in
                        // `const N: u8 = 2u16`, to retain both cast operations.
                        if let Some((literal, ty)) = value.rsplit_once(" as ")
                            && matches!(
                                ty,
                                "u8" | "u16" | "u32" | "u64" | "u128" | "bytes" | "address"
                            )
                        {
                            defs.push_str(&format!("{prefix}const {name}: {ty} = {literal}\n"));
                        } else {
                            defs.push_str(&format!("{prefix}const {name} = {value}\n"));
                        }
                    }
                }
                format!("{}{}{}", prelude, defs, res)
            } else {
                format!("{}{}", prelude, res)
            }
        } else {
            format!("{}{}", prelude, res)
        };
        self.opt.end_print_session();
        out
    }

    fn print_inner(&self, node: &IR<X>) -> String {
        if let Some(name) = self.source_constant(node) {
            return format!("{}{name}", self.line_prefix());
        }
        match node {
            IR::Ext(x) => return x.print_extension(self),
            IR::IRLEAVE { depth, value } => {
                let prefix = self.line_prefix();
                return match value {
                    Some(expr) => format!("{prefix}ir_leave({depth}, {})", self.print_inline(expr)),
                    None => format!("{prefix}ir_leave({depth})"),
                };
            }
            _ => (),
        }
        if let Some(pss) = node.as_param1_single() {
            return self.print_param1_single(pss);
        }
        if let Some(pss) = node.as_param2_single() {
            return self.print_param2_single(pss);
        }
        if let Some(line) = self.format_fin_node(node) {
            return line;
        }
        if let Some(line) = self.format_kv_put(node) {
            return line;
        }
        if let Some(line) = self.format_log_node(node) {
            return line;
        }
        if let Some(line) = node.as_array().and_then(|arr| self.format_array_block(arr)) {
            return line;
        }
        let code: Bytecode = Bytecode::try_from_u8(node.bytecode()).expect("valid IR opcode");
        if code == Bytecode::NEWLIST {
            return maybe!(
                self.opt.flatten_array_list,
                format!("{}[]", self.line_prefix()),
                format!("{}list {{}}", self.line_prefix())
            );
        }
        if code == Bytecode::NEWMAP {
            return format!("{}map {{}}", self.line_prefix());
        }
        if let Some(line) = self.format_call_instruction(node, code) {
            return line;
        }
        if let Some(line) = self.format_opty_double(code, node) {
            return line;
        }
        if let Some(line) = self.format_unary_triple(node) {
            return line;
        }
        self.print_descriptive(node)
    }
    /// Inline printing (equivalent to `print_sub_inline`).
    pub fn print_inline(&self, node: &IR<X>) -> String {
        if let Some(name) = self.source_constant(node) {
            return name;
        }
        // Cast nodes need explicit render to keep `100u64`/`100 as u64` shape.
        // Returning only recovered literal text here would drop the type suffix/cast.
        if let Some(single) = node.as_single() {
            use Bytecode::*;
            match single.inst {
                CU8 | CU16 | CU32 | CU64 | CU128 => {
                    if let Some(literal) = self.literal_from_node(node) {
                        // `push_num` encodes larger integers as CU32/CU64/CU128 over raw
                        // PBUF bytes. That cast is an encoding detail, not source syntax.
                        // Keep decompilation stable by printing the plain number in this case.
                        let encoded_numeric = single
                            .subx
                            .as_params()
                            .is_some_and(|p| matches!(p.inst, Bytecode::PBUF | Bytecode::PBUFL));
                        if encoded_numeric {
                            return literal.text;
                        }

                        let suffix = match single.inst {
                            CU8 => "u8",
                            CU16 => "u16",
                            CU32 => "u32",
                            CU64 => "u64",
                            CU128 => "u128",
                            _ => unreachable!(),
                        };
                        return maybe!(
                            self.opt.simplify_numeric_as_suffix
                                && Self::can_use_numeric_suffix(Some(&literal)),
                            format!("{}{}", literal.text, suffix),
                            format!("{} as {}", literal.text, suffix)
                        );
                    }
                }
                _ => {}
            }
        }

        if let Some(literal) = self.literal_from_node(node) {
            return self.const_substituted_text(&literal.text);
        }
        // Inline contexts must not apply root-block trimming or emit lib prelude.
        // Otherwise, an `IRBLOCK` printed with `tab == 0` may lose its `{}` wrapper,
        // which can break parsing/semantics when used as an expression (e.g. call args).
        let mut opt = self.opt.with_tab(0);
        opt.trim_root_block = false;
        opt.context = PrintContext::Expr;
        opt.inline_mode = true;
        let inline = Self {
            opt,
            hosts: self.hosts,
            constants: self.constants.clone(),
            result_exit: self.result_exit,
            policy: self.policy.clone(),
        };
        // IMPORTANT: inline printing must never emit file-level prelude or const
        // definitions. Those are handled by the outer/top-level `print()` only.
        // Using `print()` here would drain `pending consts` and inject `const ...`
        // lines into expression contexts (e.g. call args), breaking parsing/semantics.
        let substr = inline.print_inner(node);
        if substr.contains('\n') {
            let t = substr.trim();
            // Preserve block braces for expression blocks.
            // Stripping `{ ... }` breaks roundtrip for multi-statement blocks
            // used in inline contexts (e.g. `var x = { log('t', 1); 0 }`).
            if t.starts_with('{') && t.ends_with('}') && t.len() >= 2 {
                return t.to_owned();
            }
            // Fold to one line, trimming per-line indentation so `if c {\n  1\n}`
            // renders as `if c { 1 }` instead of `if c {   1 }`. Line trimming is
            // safe: string literals escape newlines, so a physical line never
            // ends inside a literal.
            return t
                .lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .collect::<Vec<_>>()
                .join(" ");
        }
        substr
    }

    pub fn print_sub(&self, node: &IR<X>) -> String {
        if node.subs() == 0 && !matches!(node, IR::IRLEAVE { .. } | IR::Ext(_)) {
            return self.print_descriptive(node);
        }
        let child = self.child();
        let mut buf = String::from("\n") + &child.print(node);
        buf += &(String::from("\n") + &self.opt.indent.repeat(self.opt.tab));
        buf
    }

    pub fn print_newline(&self, node: &IR<X>) -> String {
        let child = self.child();
        let sub = child.print(node);
        let emp = sub.replace(" ", "").replace("\n", "");
        if !emp.is_empty() {
            let mut buf = String::from("\n") + &sub;
            buf += &(String::from("\n") + &self.opt.indent.repeat(self.opt.tab));
            buf
        } else {
            emp
        }
    }

    pub fn print_subx_suby_op(&self, dbl: &IRNodeDouble<X>, op: &str) -> String {
        let inline_opt = self.with_tab(0);
        let mut subx = inline_opt.print_inline(&*dbl.subx);
        let mut suby = inline_opt.print_inline(&*dbl.suby);
        // A runtime integer operation can be the only trace of a named
        // constant. Reprinting two bare literals would fold them, or even
        // reject a valid runtime fault (e.g. division by zero).
        if self.can_bind_literals()
            && OpTy::from_bytecode(dbl.inst).is_ok_and(OpTy::folds_uint_literals)
            && let Some((base, casts)) = self.bare_uint(&dbl.subx)
            && self.bare_uint(&dbl.suby).is_some()
        {
            subx = inline_opt.runtime_literal(base, &casts);
        }
        let wrapx = dbl.subx.as_ext().is_some_and(PrintExtension::parenthesized);
        let wrapy = dbl.suby.as_ext().is_some_and(PrintExtension::parenthesized);
        let (clv, is_right_assoc) = match OpTy::from_bytecode(dbl.inst) {
            Ok(t) => (t.level(), t.is_right_assoc()),
            _ => (0, false),
        };
        let llv = dbl.subx.level();
        let rlv = dbl.suby.level();

        // Parenthesize children to preserve the original IR tree semantics.
        // - For left-associative ops, wrap the right child on equal precedence.
        // - For right-associative ops (currently only `**`), wrap the left child on equal precedence.
        let need_wrap_left = !wrapx
            && ((clv > 0 && llv > 0 && (clv > llv || (is_right_assoc && clv == llv)))
                || Self::is_choose_node(&*dbl.subx)
                || Self::is_item_set_node(&*dbl.subx)
                || Self::is_compound_item_assign_node(&*dbl.subx));
        if need_wrap_left {
            subx = format!("({})", &subx);
        }

        let need_wrap_right = !wrapy
            && ((clv > 0 && rlv > 0 && (clv > rlv || (!is_right_assoc && clv == rlv)))
                || Self::is_choose_node(&*dbl.suby)
                || Self::is_item_set_node(&*dbl.suby)
                || Self::is_compound_item_assign_node(&*dbl.suby));
        if need_wrap_right {
            suby = format!("({})", &suby);
        }
        format!("{} {} {}", subx, op, suby)
    }
}
