/// FitSH spelling in source order, with the standard host ID, result and arity.
pub type ActDefTy = (u8, &'static str, ValueTy, usize);

macro_rules! bindings {
    ($family:ident, $( $host:ident ),+ $(,)?) => {
        [$({
            let host = vmwire::catalog::standard::$host;
            assert!(host.row.family == Bytecode::$family as u8);
            (host.row.id, host.source_name, host.row.ret, host.source_arity)
        }),+]
    };
}

pub const ACTION_DEFS: [ActDefTy; 14] = bindings!(
    ACTION,
    TRANSFER_HAC_TO,
    TRANSFER_HAC_FROM,
    TRANSFER_HAC_FROM_TO,
    TRANSFER_SAT_TO,
    TRANSFER_SAT_FROM,
    TRANSFER_SAT_FROM_TO,
    TRANSFER_HACD_SINGLE_TO,
    TRANSFER_HACD_TO,
    TRANSFER_HACD_FROM,
    TRANSFER_HACD_FROM_TO,
    HACD_INSC_EDIT,
    TRANSFER_ASSET_TO,
    TRANSFER_ASSET_FROM,
    TRANSFER_ASSET_FROM_TO,
);

pub const ACTION_ENV_DEFS: [ActDefTy; 5] = bindings!(
    ACTENV,
    ENV_HEIGHT,
    TX_MAIN_ADDR,
    BLOCK_AUTHOR_ADDR,
    TX_MESSAGE_NUM,
    TX_BLOB_NUM,
);

pub const ACTION_VIEW_DEFS: [ActDefTy; 21] = bindings!(
    ACTVIEW,
    BALANCE_COIN,
    BALANCE_ASSET,
    BALANCE_FUNGIBLE,
    ASSET_META,
    BALANCE_TABLE_CHECK,
    BALANCE_FUNGIBLE_BATCH,
    CHECK_SIGNATURE,
    SIGSET_COUNT,
    SIGSET_AT_LEAST,
    HACD_INSC_NUM,
    HACD_INSC_GET,
    HACD_NAME_LIST,
    HACD_OWNER_ADDRS,
    HACD_SMELT,
    HACD_NUMBER_BATCH,
    HACD_VISUAL_GENE_BATCH,
    HACD_LIFE_GENE_BATCH,
    TX_MESSAGE,
    TX_MESSAGE_SINGLE,
    TX_BLOB,
    TX_BLOB_SIZE,
);

pub fn search_act_by_id(id: u8, exts: &[ActDefTy]) -> Option<&ActDefTy> {
    exts.iter().find(|def| def.0 == id)
}

pub fn search_act_name_by_id(id: u8, exts: &[ActDefTy]) -> &'static str {
    match search_act_by_id(id, exts) {
        Some(def) => def.1,
        _ => "__unknown__",
    }
}
