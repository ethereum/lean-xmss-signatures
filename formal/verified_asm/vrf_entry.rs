//! Thin `no_std` FFI entry shim compiled by `formal/scripts/gen-asm.sh` for leanVRF.
//!
//! Calls `eth_xmss_vrf::vrf::verify_bytes` directly (compiled in zero-dependency `no_std`
//! mode using `src/keccak/scalar.rs`) and wraps it with the single C-ABI entrypoint
//! `vrf_verify` and standalone scalar `memcpy`/`memset`/`memcmp` (from `runtime.rs`)
//! so `src/` keeps `#![forbid(unsafe_code)]`.
//!
//! This file is the direct source of the pinned, formally verified
//! `vrf-verify-{x86_64,aarch64}.s` artifacts in this directory (hash-pinned in `SHA256SUMS`
//! and proved against `LeanVrf.verify` in `formal/EthVRF/`).

#![no_std]

extern crate eth_xmss_vrf;

mod runtime;

use eth_xmss_vrf::vrf::{PROOF_LEN, PUBLIC_KEY_LEN, verify_bytes};

/// Single C-ABI entry point matching `VrfAsm.Statement.checkedErrorCode`:
/// - `0`: valid proof (and the 40-byte VRF output is `proof[0..40]`)
/// - `1`: invalid proof
/// - `2`: null `pk` (with non-zero `pk_len`)
/// - `3`: `pk_len != 40` (including `pk_len == 0`)
/// - `4`: null `proof` (with non-zero `proof_len`)
/// - `5`: `proof_len != 1320` (including `proof_len == 0`)
///
/// # Safety
/// When `pk_len == 40`, `proof_len == 1320`, and both pointers are non-null, `pk` and `proof`
/// must point to readable buffers of those lengths. Otherwise no pointer is dereferenced.
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vrf_verify(
    pk: *const u8,
    pk_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
) -> i32 {
    if pk_len == 0 {
        return 3;
    }
    if pk.is_null() {
        return 2;
    }
    if pk_len != PUBLIC_KEY_LEN {
        return 3;
    }
    if proof_len == 0 {
        return 5;
    }
    if proof.is_null() {
        return 4;
    }
    if proof_len != PROOF_LEN {
        return 5;
    }
    let pk = unsafe { &*pk.cast::<[u8; PUBLIC_KEY_LEN]>() };
    let proof = unsafe { &*proof.cast::<[u8; PROOF_LEN]>() };
    if verify_bytes(pk, slot, proof).is_ok() {
        0
    } else {
        1
    }
}
