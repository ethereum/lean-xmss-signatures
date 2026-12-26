module

public import EthVRF.Statements.Arm
public import EthVRF.Statements.BinaryArm

@[expose] public section

/-!
# Comparator challenge: AArch64 leanVRF assembly and linked-ELF theorems

Imports only `EthVRF.Statements.{Arm,BinaryArm}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-vrf-arm.json` against `EthVRF.Proofs.VrfAsm.Arm`.
-/

namespace VrfAsm.Arm

open VrfAsm.Statement VrfAsm.Statement.Arm VrfAsm.Statement.BinaryArm

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading any data memory, verifies valid inputs identically to `LeanVrf.verify` under AAPCS64 ABI
with memory confinement, and preserves all memory outside its stack upon return. -/
theorem vrf_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧ VerifyValidConfined ∧ VerifyValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyArmElf` satisfies the
confined correctness theorems for `vrf_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end VrfAsm.Arm
