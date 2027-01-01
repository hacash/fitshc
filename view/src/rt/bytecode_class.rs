//! burn-infrastructure opcode classification gate.
//!
//! Exactly ONE wildcard-free `match` over `Bytecode` that puts every opcode
//! into one of four displacement classes. Adding a `Bytecode` variant breaks
//! this compile until the new opcode is classified here — that failure IS the
//! gate: burn relocation silently mis-patches any jump form it does not know
//! about, so a new opcode must be looked at, not defaulted.
//!
//! The burn whitelist (plan tasks 2/3/6) admits only [`OpcodeClass::JumpRelLong`]
//! (`JMPSL` / `BRSL` / `BRSLN`) inside a burnable function. [`OpcodeClass::JumpAbs`]
//! (`JMPL` / `BRL`, absolute target) and [`OpcodeClass::JumpShort`]
//! (`JMPS` / `BRS`, 8-bit displacement) make the function non-burnable: an
//! absolute target is a layout address no displacement fixup can express, and a
//! short displacement has no room for region-growth deltas.
//!
//! Codec-safe (no feature gate), mirroring `bytecode.rs` — the classifier is
//! usable from the wire-decode layer and the fitshc burn core alike.
//!
//! registration: whoever changes jump emission
//! (`vm/src/ir/compile.rs`), literal encoding, backend lowering, constant
//! degradation, or the `ContractSto` layout MUST re-run the shape tests and
//! differential tests; this classifier and `asm_decode::jump_dest_of` must
//! keep agreeing on displacement geometry.

use super::Bytecode;

/// Displacement class of one opcode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpcodeClass {
    /// Relative long jump: 2-byte big-endian i16 displacement, relative to the
    /// pc after the displacement (`dest = disp_off + 2 + disp`). The only jump
    /// form a burnable function may contain (`JMPSL` / `BRSL` / `BRSLN`).
    JumpRelLong,
    /// Absolute jump: 2-byte big-endian u16 absolute code offset
    /// (`JMPL` / `BRL`). Forbidden in burnable functions.
    JumpAbs,
    /// Short jump: 1-byte i8 displacement relative to the pc after the
    /// displacement (`JMPS` / `BRS`). Forbidden in burnable functions.
    JumpShort,
    /// No displacement operand (everything else, reserved slots included).
    NoDisp,
}

use OpcodeClass::*;

/// Classify every opcode. Wildcard-free on purpose: a newly added `Bytecode`
/// variant fails to compile here until it is classified.
/// Reserved byte slots (`____________XX`) carry no displacement — they are
/// `NoDisp` by construction and never appear in a decoded valid stream
/// (`metadata().valid == false`).
// P1 audit keep: the reserved variant names are verbatim opcode-table text
// (consensus wire naming, same as the enum definition); not renamed.
#[allow(clippy::just_underscores_and_digits)]
pub const fn classify_bytecode(op: Bytecode) -> OpcodeClass {
    use Bytecode::*;
    match op {
        // row 0: protocol-family window
        ACTION | ____________01 | ____________02 | ____________03 | ____________04
        | ____________05 | ACTVIEW | ACTENV | NTENV | NTCTL | NTFUNC | ____________0b
        | ____________0c | ____________0d | ____________0e | ____________0f => NoDisp,
        // row 1: code-call family
        ____________10 | ____________11 | CODE_CALL | CALL | CALLEXT | CALLEXTVIEW
        | CALLUSEVIEW | CALLUSEPURE | CALLTHIS | CALLSELF | CALLSUPER | CALLSELFVIEW
        | CALLSELFPURE | ____________1d | ____________1e | ____________1f => NoDisp,
        // row 2: push immediates
        PU8 | PU16 | PBUF | PBUFL | P0 | P1 | P2 | P3 | PNIL | PNBUF | PTRUE | PFALSE
        | ____________2c | ____________2d | ____________2e | ____________2f => NoDisp,
        // row 3: cast / type
        CU8 | CU16 | CU32 | CU64 | CU128 | ____________35 | CBYTES | CTO | TNIL | TLIST | TMAP
        | TIS | TID | ____________3d | ____________3e | ____________3f => NoDisp,
        // row 4: stack / bytes+buffer
        DUP | DUPN | POP | POPN | ROLL0 | ROLL | SWAP | REV | CAT | JOIN | BYTE | CUT | LEFT
        | RIGHT | LDROP | RDROP => NoDisp,
        // row 5: overflow / bytes write / compo create+mutate
        SIZE | CHOOSE | BUFSET | ____________53 | ____________54 | ____________55
        | ____________56 | ____________57 | NEWLIST | NEWMAP | PACKLIST | PACKMAP | INSERT
        | REMOVE | CLEAR | MERGE => NoDisp,
        // row 6: compo read / transform
        LENGTH | HASKEY | ITEMGET | KEYS | VALUES | TAKEFIRST | TAKELAST | APPEND | CLONE
        | UNPACK | PACKTUPLE | TUPLE2LIST | ITEMSET | ITEMCAT | ____________6e | ____________6f => {
            NoDisp
        }
        // row 7: global/memory + locals
        GPUT | GGET | MPUT | MGET | MONCE | MTAKE | MPATCH | ____________77 | ____________78
        | XLG | XOP | GET | PUT | GETX | PUTX | ALLOC => NoDisp,
        // row 8: locals / free / heap
        GET0 | GET1 | GET2 | GET3 | ____________84 | ____________85 | ____________86
        | ____________87 | ____________88 | HREADUL | HREADU | HWRITEXL | HWRITEX | HREAD
        | HWRITE | HGROW => NoDisp,
        // row 9: log / status / storage
        LOG1 | LOG2 | LOG3 | LOG4 | ____________94 | ____________95 | SPUT | SGET | SSTAT
        | SLOAD | SPATCH | SEDIT | SDEL | SNEW | SRECV | SRENT => NoDisp,
        // row A: logic+compare / bit
        AND | OR | EQ | NEQ | LT | GT | LE | GE | NOT | ____________a9 | ____________aa | BSHR
        | BSHL | BXOR | BOR | BAND => NoDisp,
        // row B: scalar arithmetic
        ADD | SUB | MUL | DIV | MOD | POW | SQRT | SQRTUP | MAX | MIN | CLAMP | ABSDIFF | INC
        | DEC | ____________be | ____________bf => NoDisp,
        // row C: multi-operand arithmetic / finance
        ADDMOD | MULMOD | MULADD | MULSUB | DIVUP | DIVEXACT | MULDIV | MULDIVUP
        | ____________c8 | ____________c9 | FINPOW3 | FINP4 | FINP3 | FIN4 | FIN3 | FIN2 => NoDisp,
        // row D: reserved for future opcode families — classified, not matched
        // by a wildcard, so a future family still lands here consciously.
        ____________d0 | ____________d1 | ____________d2 | ____________d3 | ____________d4
        | ____________d5 | ____________d6 | ____________d7 | ____________d8 | ____________d9
        | ____________da | ____________db | ____________dc | ____________dd | ____________de
        | ____________df => NoDisp,
        // row E: branch (the three classes) + control+return
        JMPSL | BRSL | BRSLN => JumpRelLong,
        JMPL | BRL => JumpAbs,
        JMPS | BRS => JumpShort,
        ____________e7 | ____________e8 | ____________e9 | REQ | AST | ERR | ABT | RET | END => {
            NoDisp
        }
        // row F: IR nodes (never in runtime bytecode) / gas+misc
        IRBYTECODE | IRLISTR | IRBLOCK | IRBLOCKR | IRIF | IRIFR | IRWHILE | IRBREAK
        | IRCONTINUE | IRLEAVE | IRLIST | ____________fb | ____________fc | BURN | NOP | NT => {
            NoDisp
        }
    }
}

/// Displacement operand width in bytes for a jump class (`None` = not a jump).
/// Widths mirror `Bytecode::metadata().param` on the jump rows.
pub const fn jump_disp_width(op: Bytecode) -> Option<usize> {
    match classify_bytecode(op) {
        JumpRelLong | JumpAbs => Some(2),
        JumpShort => Some(1),
        NoDisp => None,
    }
}

/// The burn whitelist predicate (plan tasks 2/3): the only jump form a
/// burnable function may contain.
pub const fn is_burnable_jump(op: Bytecode) -> bool {
    matches!(classify_bytecode(op), JumpRelLong)
}
