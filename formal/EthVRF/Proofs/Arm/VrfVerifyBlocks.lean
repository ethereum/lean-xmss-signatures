module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.VrfVerify
meta import EthVRF.Asm.Arm.VrfVerify
public import EthVRF.Asm.Arm.Rodata
meta import EthVRF.Asm.Arm.Rodata

/-!
# Symbolic execution of AArch64 `vrf_verify` blocks
-/

namespace EthVRF.Proofs.Arm.VrfVerify

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sNil : SState := init [] .sp
def sB6  : SState := init [(192, true)] (.ptr 0 192)
def sFrm : SState := init [(192, true)] (.ptr 0 0)

sym_block vrf_b0  := exec VrfVerify.b0  sNil
sym_block vrf_b1  := exec VrfVerify.b1  sNil
sym_block vrf_b2  := exec VrfVerify.b2  sNil
sym_block vrf_b3  := exec VrfVerify.b3  sNil
sym_block vrf_b4  := exec VrfVerify.b4  sNil
sym_block vrf_b5  := exec VrfVerify.b5  sNil
sym_block vrf_b6  := exec VrfVerify.b6  sB6
sym_block vrf_b7  := exec VrfVerify.b7  sFrm
sym_block vrf_b8  := exec VrfVerify.b8  sNil
sym_block vrf_b9  := exec VrfVerify.b9  sFrm
sym_block vrf_b10 := exec VrfVerify.b10 sFrm
sym_block vrf_b11 := exec VrfVerify.b11 sNil
sym_block vrf_b12 := exec VrfVerify.b12 sFrm
sym_block vrf_b13 := exec VrfVerify.b13 sFrm
sym_block vrf_b14 := exec VrfVerify.b14 sNil
sym_block vrf_b15 := exec VrfVerify.b15 sNil
sym_block vrf_b16 := exec VrfVerify.b16 sNil
sym_block vrf_b17 := exec VrfVerify.b17 sNil

end

end EthVRF.Proofs.Arm.VrfVerify
