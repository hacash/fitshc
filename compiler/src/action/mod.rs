//! P2SH wallet / SDK tooling: derives the canonical Merkle tree, `scriptmh` address, and per-leaf
//! proofs from `(libs, codeconf, lockbox)` leaves. No consensus mutation.

use field::{Address, BytesW2, Hash, Uint1};

use crate::contract::ContractAddrListW1;
use crate::rt::CodeConf;
use sys::Ret;

pub use vmwire::rt::p2sh::*;

/// A single P2SH leaf: `(adrlibs, codeconf, lockbox)`. Both `adrlibs` and `codeconf`
/// are part of the leaf commitment — differing them changes the `scriptmh` address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct P2shLeafSpec {
    pub adrlibs: ContractAddrListW1,
    pub codeconf: CodeConf,
    pub lockbox: BytesW2,
}

#[derive(Debug, Clone)]
pub struct P2shLeaf {
    pub spec: P2shLeafSpec,
    pub leaf_hash: Hash,
}

/// Merkle tree root result.
#[derive(Debug, Clone)]
pub struct P2shTreeCalc {
    pub root_sha3: Hash,
    pub payload20: [u8; 20],
    pub address: Address,
}

/// Canonical Merkle rule: if a level has an odd count, promote the last node to next level.
#[derive(Debug, Clone, Copy, Default)]
pub enum MerkleRule {
    #[default]
    PromoteLastWhenOdd,
}

/// A canonical P2SH Merkle tree (leaves sorted by leaf commitment hash).
#[derive(Debug, Clone)]
pub struct P2shMerkleTree {
    rule: MerkleRule,
    leaves: Vec<P2shLeaf>,  // canonical order
    levels: Vec<Vec<Hash>>, // levels[0] = leaves hashes, levels.last() = [root]
    calc: P2shTreeCalc,
}

/// Tool "class" wrapper: contains the canonical construction algorithms and helpers.
pub struct P2shTool;

impl P2shTool {
    /// Build a canonical Merkle tree from raw leaf specs. Leaves are committed with the
    /// consensus leaf hash, sorted by `leaf_hash` ascending (bytewise); duplicate hashes are rejected.
    pub fn build_canonical_tree(
        specs: Vec<P2shLeafSpec>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<P2shMerkleTree> {
        Self::build_tree(specs, true, policy)
    }

    /// Build a Merkle tree from leaf specs in **source order** (no hash-sort).
    /// FitSH `lockscript` leaves keep declaration order as their merkle index.
    pub fn build_source_order_tree(
        specs: Vec<P2shLeafSpec>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<P2shMerkleTree> {
        Self::build_tree(specs, false, policy)
    }

    fn build_tree(
        specs: Vec<P2shLeafSpec>,
        sort: bool,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<P2shMerkleTree> {
        if specs.is_empty() {
            return fail!("p2sh tool: leaf specs cannot be empty");
        }
        let mut leaves: Vec<_> = specs
            .into_iter()
            .map(|spec| {
                let leaf_hash = p2sh_leaf_hash(&spec.adrlibs, spec.codeconf, &spec.lockbox);
                P2shLeaf { spec, leaf_hash }
            })
            .collect();
        if sort {
            leaves.sort_by(|a, b| a.leaf_hash.as_bytes().cmp(b.leaf_hash.as_bytes()));
        }
        for i in 1..leaves.len() {
            if leaves[i - 1].leaf_hash == leaves[i].leaf_hash {
                return fail!(
                    "p2sh tool: duplicate leaf hash {}",
                    hex::encode(leaves[i].leaf_hash.as_bytes())
                );
            }
        }
        Self::build_tree_from_ordered_leaves(MerkleRule::PromoteLastWhenOdd, leaves, policy)
    }

    /// Convenience: build a canonical tree from lockboxes that share the same libs + codeconf.
    pub fn build_canonical_tree_shared_libs(
        adrlibs: ContractAddrListW1,
        codeconf: CodeConf,
        lockboxes: Vec<BytesW2>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<P2shMerkleTree> {
        if lockboxes.is_empty() {
            return fail!("p2sh tool: lockbox list cannot be empty");
        }
        let specs: Vec<_> = lockboxes
            .into_iter()
            .map(|lockbox| P2shLeafSpec {
                adrlibs: adrlibs.clone(),
                codeconf,
                lockbox,
            })
            .collect();
        Self::build_canonical_tree(specs, policy)
    }

    fn build_tree_from_ordered_leaves(
        rule: MerkleRule,
        leaves: Vec<P2shLeaf>,
        policy: &chain_policy::ChainPolicy,
    ) -> Ret<P2shMerkleTree> {
        let mut levels: Vec<Vec<Hash>> = vec![];
        let mut cur: Vec<Hash> = leaves.iter().map(|l| l.leaf_hash).collect();
        levels.push(cur.clone());

        while cur.len() > 1 {
            let mut next: Vec<Hash> = Vec::with_capacity(cur.len().div_ceil(2));
            let mut i = 0usize;
            while i < cur.len() {
                let left = cur[i];
                let right = if i + 1 < cur.len() {
                    cur[i + 1]
                } else {
                    match rule {
                        MerkleRule::PromoteLastWhenOdd => {
                            next.push(left);
                            i += 1;
                            continue;
                        }
                    }
                };
                next.push(p2sh_branch_hash(&left, &right));
                i += 2;
            }
            cur = next.clone();
            levels.push(next);
        }

        let root_sha3 = levels.last().unwrap()[0];
        let payload20 = p2sh_ripemd160(root_sha3.as_bytes());
        let address = create_scriptmh_addr(payload20, policy)?;
        Ok(P2shMerkleTree {
            rule,
            leaves,
            levels,
            calc: P2shTreeCalc {
                root_sha3,
                payload20,
                address,
            },
        })
    }
}

impl P2shMerkleTree {
    pub fn address(&self) -> Address {
        self.calc.address
    }
    pub fn root_sha3(&self) -> Hash {
        self.calc.root_sha3
    }
    pub fn leaves(&self) -> &Vec<P2shLeaf> {
        &self.leaves
    }
    pub fn merkle_rule(&self) -> MerkleRule {
        self.rule
    }

    /// Return the Merkle proof path (siblings + posi) for the leaf at canonical index `idx`.
    /// `posi` matches consensus `get_merkel()`: `0`=sibling on LEFT, `1`=sibling on RIGHT.
    pub fn proof_for_index(&self, idx: usize) -> Ret<MerkelStuffs> {
        if idx >= self.leaves.len() {
            return fail!(
                "p2sh tool: leaf index {} overflow (len={})",
                idx,
                self.leaves.len()
            );
        }
        let mut path: Vec<PosiHash> = vec![];
        let mut i = idx;
        // levels[0] is leaf level, levels.last() is root level (len==1)
        for level in &self.levels[..self.levels.len() - 1] {
            let n = level.len();
            let sib = if i.is_multiple_of(2) {
                if i + 1 < n {
                    Some((i + 1, 1u8)) // sibling on the right
                } else {
                    None // odd tail was promoted
                }
            } else {
                Some((i - 1, 0u8)) // sibling on the left
            };
            if let Some((sib_idx, posi)) = sib {
                path.push(PosiHash {
                    posi: Uint1::from(posi),
                    hash: level[sib_idx],
                });
            }
            i /= 2;
        }
        MerkelStuffs::from(path)
    }

    pub fn select_index_by_leaf_hash(&self, leaf_hash: &Hash) -> Ret<usize> {
        self.leaves
            .iter()
            .position(|l| &l.leaf_hash == leaf_hash)
            .ok_or_else(|| {
                sys::Error::fault(format!(
                    "p2sh tool: leaf hash {} not found",
                    hex::encode(leaf_hash.as_bytes())
                ))
            })
    }

    pub fn select_index_by_spec(
        &self,
        adrlibs: &ContractAddrListW1,
        codeconf: CodeConf,
        lockbox: &BytesW2,
    ) -> Ret<usize> {
        self.leaves
            .iter()
            .position(|l| {
                &l.spec.adrlibs == adrlibs
                    && l.spec.codeconf == codeconf
                    && &l.spec.lockbox == lockbox
            })
            .ok_or_else(|| {
                sys::Error::fault("p2sh tool: leaf (libs, codeconf, lockbox) not found".to_owned())
            })
    }
}
