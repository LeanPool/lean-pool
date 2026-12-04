/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.Candidate28SplitDiscriminant

/-! # Candidate 28 det catalog

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

namespace Candidate28DetCatalog

/-- The index data used in the quadratic-form certificates. -/
def index (delta : ℕ) : Fin 259 :=
  ⟨(((freelyPackedNat%[
      0x1020000000000000001010000000000,
      0x0000000000002000000000000000001fe000000000fe0000000000000000fd00,
      0x000000000000000000001f8000000000fb00001f400000000000000000000000,
      0x0000f900001f0f70000000000000000f60000000f500001e8000000000000000,
      0x0000000000000000001e6f20000000000000000f100000000000000000000000,
      0x00f00000000ef0000000ee00000000000000000000001daec0000000eb00001d,
      0x4000000000e90000000e800000000000001ce0000000000000001cc000000000,
      0xe50000000000000000000000000000000000e400001c6e200000000000001c2e,
      0x000000000000001be000000000de00001badc0000000000000000db000000000,
      0x00001b40000000000000000000000000000000001b2d80000000000000000000,
      0x000000000000000d70000000d60000000000000000d500000000000000000000,
      0x001a8d30000000d200001a2000000000d0000000000000000000000019e00000,
      0x000000000019c000000000cd0000000000000000cc0000000000000000cb0000,
      0x194c90000000c8000018ec6000000000000018a000000000c400001860000000,
      0x00000000000000000000c2000018200000000000000000000000000000000018,
      0x0000000000000000000bf0000000000000000be0000000bd0000000bc0000000,
      0xbb0000000000000000000000174b90000000b8000016e000000000b60000000b,
      0x50000000000000168000000000000000166000000000b2000000000000000000,
      0x0000000000000000b10000160000000000af000015cad0000000000000158000,
      0x000000ab0000154000000000000000000000000000a900001500000000000000,
      0x0000000000000000000014ea60000000000000000000000000000000000a5000,
      0x0000a40000000a30000000a20000000000000000000000142000000000a00000,
      0x13e0000000009e00000009d00000000000001380000000000000001360000000,
      0x009a000000000000000099000000000000000098000012e96000000095000012,
      0x80000000000000001260000000009200001229000000000000000008f0000000,
      0x8e000011a0000000000000000000000000000000001188b00000000000000008,
      0xa000000000000000000000000089000000088000000087000000000000000000,
      0x000010c850000000840000106000000000000000000820000000000000102000,
      0x0000000000001000000000007f00000000000000007e00000000000000007d00,
      0x000f87b00000007a00000f27800000000000000ee0000000000000000ec75000,
      0x00000000000007400000007300000e4000000000000000000000000000000000,
      0x0e27000000000000000006f00000000000000006e00000006d00000000000000,
      0x006c00000000000000000000000d66a00000006900000d000000000067000000,
      0x00000000000000000cc0000000000000000ca000000000640000000000000000,
      0x6300000000000000000000000c46100000006000000be5e00000000000000ba0,
      0x000000005c00000b60000000000000000005a00000005900000b000000000000,
      0x00000000000000000000000ae000000000000000000560000000000000000550,
      0x0000005400000005300000005200000000000000000000000a25000000004f00,
      0x0009c0000000000000000004d000000000000009800000000000000009600000,
      0x00004a000000000000000049000000000000000048000008e000000000460000,
      0x08a4400000000000000860000000000000000844100000000000000000000000,
      0x0040000007e00000000000000000000000000000000007c3d000000000000000,
      0x00000000000000000003c00000003b00000003a0000000390000000000000000,
      0x00000007000000000037000006c0000000003500000003400000000000000660,
      0x0000000000000006400000000031000000000000000030000000000000000000,
      0x000005e2e00000002d00000580000000000000000560000000002a0000052280,
      0x00000000000000027000000026000004a0000000000000000000000000000000,
      0x0004823000000000000000022000000000000000000000000021000000020000,
      0x00001f000000000000000000000003c1d00000001c00000360000000001a0000,
      0x00019000000000000003000000000000000002e0000000001600000000000000,
      0x001500000000000000001400000261200000001100000200f000000000000001,
      0xc0000000000d00000180b00000000000000000a0000000090000010000000000,
      0x00000000000000000000000000e0600000000000000000500000000000000000,
      0x4000000003000000000000000002000000000000000000000000200000000000
    ] :
            ℕ) >>>
          (9 * delta)) %
        512) %
      259,
    Nat.mod_lt _ (by decide)⟩

private def value (i : Fin 259) : ℕ :=
  ((freelyPackedNat%[
      0x17c2f45dd,
      0xbab742e45bdb716d6d45a5b49672cc595b0b612be570ad95a2aed5cab1556a85,
      0x4ca8b4f69c528a4b4928ed1ca2b44286d0ca093f676cec9b9362684c59893025,
      0xecb895b296504989212364648890b2123ec788eb1a232c558991122043c8710b,
      0x61642884b0820e41581b021fc3f57e0fb5f63e57c0f75e83cd77aef1d63a8748,
      0xe81cab9071ae21c237d6eadc1b43606bad71ac35569ad21a2b44678ce19ab256,
      0x48c718830c610bf57e2f85eabb172add5b0b41642c5588b015eabc56aab5562a,
      0x4540a7546a8c5089f13c2704ca9913025d4b093522a404708b51622844a8910e,
      0xa1842a831042053ea7b0f21e03b8760e69cc390714de1b535a6a0d019832a640,
      0xc698c30a5f4be1702da574ae14c290510a01352604b49412423a454881081fa3,
      0xf07c0f51da3a0728e41b83606a8c51882f0580ac1502744e09812a240460850f,
      0xa1e0380680ca1903005d0b81542804d0981102003d05a0b01201c03004002804
    ] :
        ℕ) >>>
      (11 * i.val)) %
    2048

private def numeric (c : Candidate28FullUpgradeCode) : Prop :=
  let d := candidate28FullUpgradeDelta c
  0 ≤ d → (value (index d.toNat) : ℤ) = d

private instance (c : Candidate28FullUpgradeCode) : Decidable (numeric c) := by
  unfold numeric; infer_instance

private theorem target_norm (i : Fin 259) :
    1520 -
        Candidate28SplitDiscriminant.candidate28SplitDiscriminantNorm
          (candidate28FullUpgradeQuadTargetCross i) =
      (value i : ℤ) :=
  by
  revert i
  decide +kernel

private theorem numeric00 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (0, b, z) := by
  decide +kernel

private theorem numeric01 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (1, b, z) := by
  decide +kernel

private theorem numeric02 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (2, b, z) := by
  decide +kernel

private theorem numeric03 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (3, b, z) := by
  decide +kernel

private theorem numeric04 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (4, b, z) := by
  decide +kernel

private theorem numeric05 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (5, b, z) := by
  decide +kernel

private theorem numeric06 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (6, b, z) := by
  decide +kernel

private theorem numeric07 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (7, b, z) := by
  decide +kernel

private theorem numeric08 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (8, b, z) := by
  decide +kernel

private theorem numeric09 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (9, b, z) := by
  decide +kernel

private theorem numeric10 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (10, b, z) := by
  decide +kernel

private theorem numeric11 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (11, b, z) := by
  decide +kernel

private theorem numeric12 : ∀ b : Fin 17, ∀ z : Fin 29, numeric (12, b, z) := by
  decide +kernel

private theorem checked (c : Candidate28FullUpgradeCode) : numeric c :=
  by
  rcases c with ⟨a, b, z⟩
  fin_cases a
  · exact numeric00 b z
  · exact numeric01 b z
  · exact numeric02 b z
  · exact numeric03 b z
  · exact numeric04 b z
  · exact numeric05 b z
  · exact numeric06 b z
  · exact numeric07 b z
  · exact numeric08 b z
  · exact numeric09 b z
  · exact numeric10 b z
  · exact numeric11 b z
  · exact numeric12 b z

private theorem source_norm (c : Candidate28FullUpgradeCode) :
    1520 -
        Candidate28SplitDiscriminant.candidate28SplitDiscriminantNorm
          (candidate28FullUpgradeA c) =
      candidate28FullUpgradeDelta c :=
  by
  simp [Candidate28SplitDiscriminant.candidate28SplitDiscriminantNorm,
    candidate28FullUpgradeDelta, candidate28FullUpgradeAdjugateCross]
  ring

theorem classify (c : Candidate28FullUpgradeCode) (hc : Candidate28FullUpgradeValid c) :
    ∃ (i : Fin 259) (f : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ)),
      (candidate28FullUpgradeMatrix c).toQuadraticForm'.comp f =
        (candidate28FullUpgradeQuadTarget i).toQuadraticForm' :=
  by
  let i := index (candidate28FullUpgradeDelta c).toNat
  have h₁ : (value i : ℤ) = candidate28FullUpgradeDelta c := checked c hc
  have h₂ := target_norm i
  have h₃ := source_norm c
  have hn :
    Candidate28SplitDiscriminant.candidate28SplitDiscriminantNorm
        (candidate28FullUpgradeA c) =
      Candidate28SplitDiscriminant.candidate28SplitDiscriminantNorm
        (candidate28FullUpgradeQuadTargetCross i) :=
    by omega
  obtain ⟨f, hf⟩ :=
    Candidate28SplitDiscriminant.embed 10 (candidate28FullUpgradeA c)
      (candidate28FullUpgradeQuadTargetCross i) hn
  exact ⟨i, f, hf⟩

end Candidate28DetCatalog

end Freely290
