module

public import EthVRF.Asm.X64.VrfVerify
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.VrfVerify

/-!
# Symbolic execution of leanVRF's x86-64 `vrf_verify` blocks
-/

namespace EthVRF.Proofs.X64.VrfVerify

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

def sNil : SState := init []
def sRetOnly : SState := init [8] [(.rsp, .ptr 0 0)]

/-- Invalid-path region: 56 bytes `[stackBelow m0 48, rspOf m0 + 8)` (6 saved regs + 8B return address).
`b4` pushes 6 regs and does `subq $152, %rsp` without touching `[rsp - 200, rsp - 48)`; `b15` adds 152 back
before popping the 6 regs and returning. -/
def startB4Inv : SState := init [56] [(.rsp, .ptr 0 48)]
def startB15Inv : SState := init [56] [(.rsp, .ptr 0 (-152))]

/-- Valid-path region: 216 bytes `[stackBelow m0 208, rspOf m0 + 8)`:
offset 0 = callee return slot, offset 8 = local `rsp`, offset 208 = entry `rsp`. -/
def startB4 : SState := init [216] [(.rsp, .ptr 0 208)]
def startFrm : SState := init [216] [(.rsp, .ptr 0 8)]

def startB10 : SState :=
  (init [216, 8] [(.rsp, .ptr 0 8)] [] []
    [(.gotSlot "memcmp", 1, 0)]).withKnownBytes 1 0 8 (.label "memcmp")

end

sym_block vrf_b0 := exec VrfVerify.b0 sNil
sym_block vrf_b1 := exec VrfVerify.b1 sNil
sym_block vrf_b2 := exec VrfVerify.b2 sNil
sym_block vrf_b3 := exec VrfVerify.b3 sNil
sym_block vrf_b4_inv := exec VrfVerify.b4 startB4Inv
sym_block vrf_b4 := exec VrfVerify.b4 startB4
sym_block vrf_b5 := exec VrfVerify.b5 sNil
sym_block vrf_b6 := exec VrfVerify.b6 startFrm
sym_block vrf_b7 := exec VrfVerify.b7 startFrm
sym_block vrf_b8 := exec VrfVerify.b8 startFrm
sym_block vrf_b9 := exec VrfVerify.b9 startFrm
sym_block vrf_b10 := exec VrfVerify.b10 startB10
sym_block vrf_b11 := exec VrfVerify.b11 sNil
sym_block vrf_b12 := exec VrfVerify.b12 sNil
sym_block vrf_b13 := exec VrfVerify.b13 sRetOnly
sym_block vrf_b14 := exec VrfVerify.b14 sNil
sym_block vrf_b15_inv := exec VrfVerify.b15 startB15Inv
sym_block vrf_b15 := exec VrfVerify.b15 startFrm

end EthVRF.Proofs.X64.VrfVerify
