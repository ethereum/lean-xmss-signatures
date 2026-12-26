module

public import EthVRF.Asm.X64.Shake256
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.Shake256

/-!
# Symbolic execution of leanVRF's x86-64 `shake256` blocks
-/

namespace EthVRF.Proofs.X64.Shake256

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

/-- Frame is 408 bytes: 8 callee ret slot + 352 local + 40 saved regs (`rbx..r15`) + 8 entry ret addr. -/
def startB0 : SState :=
  (init [408, 8] [(.rsp, .ptr 0 400)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

def startB1 : SState := init []

def startB2 : SState := init [408, 16] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

def startB3 : SState := init []

def startB4 : SState := init [408] [(.rsp, .ptr 0 8)]

def startB5 : SState := init [408] [(.rsp, .ptr 0 8)]

end

sym_block shk_b0 := exec Shake256.b0 startB0
sym_block shk_b1 := exec Shake256.b1 startB1
sym_block shk_b2 := exec Shake256.b2 startB2
sym_block shk_b3 := exec Shake256.b3 startB3
sym_block shk_b4 := exec Shake256.b4 startB4
sym_block shk_b5 := exec Shake256.b5 startB5

end EthVRF.Proofs.X64.Shake256
