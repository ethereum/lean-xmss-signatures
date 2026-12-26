module

public import EthVRF.Statements.X64
public import EthVRF.Statements.BinaryX64

@[expose] public section

/-!
# Comparator challenge: x86-64 leanVRF assembly and linked-ELF theorems

Imports only `EthVRF.Statements.{X64,BinaryX64}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-vrf-x64.json` against `EthVRF.Proofs.VrfAsm.X64`.
-/

namespace VrfAsm.X64

open VrfAsm.Statement VrfAsm.Statement.X64 VrfAsm.Statement.BinaryX64

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading input memory, verifies valid inputs identically to `LeanVrf.verify` under System V ABI
with memory confinement, and preserves all memory outside its stack upon return. -/
theorem vrf_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧ VerifyValidConfined ∧ VerifyValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyX64Elf` satisfies the
confined correctness theorems for `vrf_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end VrfAsm.X64
