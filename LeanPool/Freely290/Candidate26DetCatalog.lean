/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.Candidate26SplitDiscriminant

/-! # Candidate 26 det catalog

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

namespace Candidate26DetCatalog

/-- The index data used in the quadratic-form certificates. -/
def index (delta : ℕ) : Fin 236 :=
  ⟨(((freelyPackedNat%[
      0xeb00000000000000ea0000000000000000,
      0x0000e9000000000000000000000000e80000e7e6000000000000000000000000,
      0x0000e5e4000000000000e300000000000000e2e1000000e0000000df00000000,
      0x0000dedd000000000000000000000000000000dc000000db0000000000000000,
      0x0000da00000000d90000d800000000d7000000d6000000d5000000d4000000d3,
      0x00000000000000d20000d1000000000000000000000000d00000cf0000000000,
      0x0000ce00000000000000cd00000000000000cccb000000ca0000c9c8000000c7,
      0x000000c6000000000000c500000000000000000000000000000000c400000000,
      0x00000000000000000000c300000000000000c200000000c1000000c0000000bf,
      0x000000be000000bd00000000000000bc0000bb000000000000000000000000ba,
      0x0000b9b8000000000000b700000000000000b6b5000000000000b4b3000000b2,
      0x0000b100000000b000000000000000000000afae000000000000000000000000,
      0x000000ad000000ac00000000000000000000ab00000000aa0000a900000000a8,
      0x000000a7000000a600000000000000a500000000000000a40000a30000000000,
      0x00000000000000a20000a100000000000000a0000000000000009f9e00000000,
      0x00009d9c0000009b00009a000000009900000098000000000000979600000000,
      0x0000000000000000000000000000009500000000000000000000940000000093,
      0x000092000000009100000000000000900000008f0000008e000000000000008d,
      0x00008c0000000000000000000000008b00008a89000000000000880000000000,
      0x0000878600000000000085000000008400008382000000810000008000000000,
      0x00007f7e0000000000000000000000000000007d0000007c0000000000000000,
      0x00007b000000007a000079000000007800000077000000760000007500000000,
      0x0000000000000074000073000000000000000000000000720000717000000000,
      0x00006f000000000000006e000000000000006d6c0000006b00006a6900000000,
      0x0000006800000000000067000000000000000000000000000000006600000065,
      0x000000000000000000006400000000630000620000000061000000600000005f,
      0x0000005e0000005d000000000000005c00005b0000000000000000000000005a,
      0x0000595800000000000057000000000000005655000000000000545300000000,
      0x0000525100000050000000000000000000004f4e000000000000000000000000,
      0x0000004d0000004c000000000000000000004b000000004a0000490000000048,
      0x0000004700000046000000000000000000000000000000450000440000000000,
      0x0000000000000043000042000000000000004100000000000000403f00000000,
      0x00003e3d0000003c00003b00000000000000003a000000000000393800000000,
      0x0000000000000000000000000000003700000000000000000000360000000035,
      0x000034000000003300000000000000320000003100000030000000000000002f,
      0x00002e0000000000000000000000002d00002c2b0000000000002a0000000000,
      0x0000292800000000000027000000002600002524000000230000002200000000,
      0x000021200000000000000000000000000000001f0000001e0000000000000000,
      0x00001d000000001c00001b000000001a00000019000000180000001700000016,
      0x0000000000000015000014000000000000000000000000130000121100000000,
      0x000010000000000000000f000000000000000e0d0000000c00000b0a00000009,
      0x0000000800000000000007000000000000000000000000000000000600000005,
      0x0000000000000000000004000000000300000200000000010000000000000000
    ] :
            ℕ) >>>
          (8 * delta)) %
        256) %
      236,
    Nat.mod_lt _ (by decide)⟩

private def value (i : Fin 236) : ℕ :=
  ((freelyPackedNat%[
      0xaa15229ed,
      0x30a5b4b28ed1ca2b43686508a093f67e4ec9d13766c4d59a1332644c49812e25,
      0xaca894b2764ac8d91922242c849011f23ac648ab136244448810f21c43085b08,
      0x20ec1c82b03606405809001febf87dafb1ee3d879af21e2bc0778ee1d83a874a,
      0xe61cab8d70ae11beb7c6f0dd5b836c6cad91a8345680cf59c330658ca19031d6,
      0x20c35863055fabf17aaf05dabb1742e45bab71662c857aae15aab0558aa15229,
      0x852aa2142a844fa9d536a6c4d09953225c4aa911202354608b5142244408710c,
      0x21041a800fe9fc3ea7b4f61e53c8774ee1d839a730de1b835a6a0d29a0338660,
      0xc41852f05d4b69652c8574ae1582aa530a29442604949011d230440861082003,
      0xf4780ed1d83946e8dc1aa340668cc1903105e8bc1582a04e89812a2404608810,
      0x82003c0750d01943205d0aa1342604808a1102003c06a0901001502003404004
    ] :
        ℕ) >>>
      (11 * i.val)) %
    2048

private def numeric (c : Candidate26FullUpgradeCode) : Prop :=
  let d := candidate26FullUpgradeDelta c
  0 ≤ d → (value (index d.toNat) : ℤ) = d

private instance (c : Candidate26FullUpgradeCode) : Decidable (numeric c) := by
  unfold numeric; infer_instance

private theorem target_norm (i : Fin 236) :
    1360 -
        Candidate26SplitDiscriminant.candidate26SplitDiscriminantNorm
          (candidate26FullUpgradeQuadTargetCross i) =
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

private theorem checked (c : Candidate26FullUpgradeCode) : numeric c :=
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

private theorem source_norm (c : Candidate26FullUpgradeCode) :
    1360 -
        Candidate26SplitDiscriminant.candidate26SplitDiscriminantNorm
          (candidate26FullUpgradeA c) =
      candidate26FullUpgradeDelta c :=
  by
  simp [Candidate26SplitDiscriminant.candidate26SplitDiscriminantNorm,
    candidate26FullUpgradeDelta, candidate26FullUpgradeAdjugateCross]
  ring

theorem classify (c : Candidate26FullUpgradeCode) (hc : Candidate26FullUpgradeValid c) :
    ∃ (i : Fin 236) (f : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ)),
      (candidate26FullUpgradeMatrix c).toQuadraticForm'.comp f =
        (candidate26FullUpgradeQuadTarget i).toQuadraticForm' :=
  by
  let i := index (candidate26FullUpgradeDelta c).toNat
  have h₁ : (value i : ℤ) = candidate26FullUpgradeDelta c := checked c hc
  have h₂ := target_norm i
  have h₃ := source_norm c
  have hn :
    Candidate26SplitDiscriminant.candidate26SplitDiscriminantNorm
        (candidate26FullUpgradeA c) =
      Candidate26SplitDiscriminant.candidate26SplitDiscriminantNorm
        (candidate26FullUpgradeQuadTargetCross i) :=
    by omega
  obtain ⟨f, hf⟩ :=
    Candidate26SplitDiscriminant.embed 10 (candidate26FullUpgradeA c)
      (candidate26FullUpgradeQuadTargetCross i) hn
  exact ⟨i, f, hf⟩

end Candidate26DetCatalog

end Freely290
