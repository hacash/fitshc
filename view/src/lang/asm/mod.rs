use sys::*;

pub use crate::rt::{
    AsmFormat, DecodedInst, assemble_bytecode, assemble_bytecode_as, decode_bytecode,
    disassemble_bytecode_asm, disassemble_bytecode_raw, format_bytecode,
};

pub fn disassemble_ircode_raw(codes: &[u8]) -> Ret<String> {
    crate::rt::disassemble_bytecode_raw(codes)
}

pub fn disassemble_ircode_asm(codes: &[u8]) -> Ret<String> {
    disassemble_ircode_for(codes, Default::default())
}

pub use ircode::disassemble_ircode_for;

pub fn assemble_ircode(text: &str) -> Ret<Vec<u8>> {
    if crate::rt::looks_like_asm_text(text) {
        ircode::assemble_ircode_asm(text)
    } else {
        assemble_ircode_raw(text)
    }
}

pub fn assemble_ircode_as(text: &str, format: AsmFormat) -> Ret<Vec<u8>> {
    match format {
        AsmFormat::Raw => assemble_ircode_raw(text),
        AsmFormat::Asm => ircode::assemble_ircode_asm(text),
    }
}

pub fn format_ircode(text: &str, format: AsmFormat) -> Ret<String> {
    let bytes = assemble_ircode(text)?;
    match format {
        AsmFormat::Raw => disassemble_ircode_raw(&bytes),
        AsmFormat::Asm => disassemble_ircode_asm(&bytes),
    }
}

fn assemble_ircode_raw(text: &str) -> Ret<Vec<u8>> {
    let bytes = crate::rt::assemble_bytecode_raw(text)?;
    parse_asm_body(&bytes)?;
    Ok(bytes)
}

fn parse_asm_body(bytes: &[u8]) -> Ret<crate::ir::IRNodeArray> {
    super::parse_ir_body(bytes).map_err(|e| Error::fault(e.to_string()))
}

mod ircode;
