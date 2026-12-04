/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NaturalWord364D182D4
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.DetSeventyFourPairShiftMasks
public import LeanPool.Freely290.DetSeventyFourRadicalShiftMasks
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion182
public import LeanPool.Freely290.SharedBinaryWindowBasisR512
public import LeanPool.Freely290.ShiftMaskWindowBound
public import LeanPool.Freely290.SplitPrimeBinaryWindow

/-! # Candidate 27 binary mask 677

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27BinaryMask677Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (10, 10, 16)
private def candidate27BinaryMask677Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27BinaryMask677Code) 364 :=
  candidate27NaturalWord364D182D4Criterion.naturalPair 32 85
    ![![1, 0, 0, 1], ![0, 1, 0, 3], ![0, 0, 1, 2], ![0, 0, 0, 2]] (by decide +kernel)

private def candidate27BinaryMask677Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x802288000000400022880000208,
          0x00020820802082080000400000020800208000020a0802080000228a08000020
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x88840888888888888008888880,
          0x88888088088808808888888888c8808888088888808088808888880080888888
        ]⟩,
    ⟨3, 0x4000000000000000000000000000000000000000004000000000000000000000000000⟩,
    ⟨4, 0x40000000000000⟩, ⟨5, 0x4000000000000000000000000000000000000000000000000000⟩,
    ⟨6, 0x40000000000000400000000000000000000000000000000000000000000000000⟩,
    ⟨7,
      freelyPackedNat%[
          0x400000000000004000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8, 0x400000000⟩,
    ⟨9,
      freelyPackedNat%[
          0x4000000000000040,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨11, 0x40000000000000000000000000000000000⟩, ⟨12, 0x4000000000000000000000000000000⟩,
    ⟨13, 0x40⟩,
    ⟨34,
      freelyPackedNat%[
          0x20002200000000000022000,
          0x0000000002002000204200000000000042000020000000020002000000220200
        ]⟩,
    ⟨35,
      freelyPackedNat%[
          0x220002220022222200222200022,
          0x2220220220020022022022222220222200222200202220602220002022002002
        ]⟩,
    ⟨36, 0x40000000000000000000000000000000000000000000000004000⟩,
    ⟨37,
      freelyPackedNat%[
          0x400000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨38, freelyPackedNat%[
        0x40040000000,
        0x0000000000000000000000000000000400000000040000000000000000000000
      ]⟩,
    ⟨40,
      freelyPackedNat%[
          0x400000000000000000,
          0x0000000000000000000000000000000000400000000000000000000000000000
        ]⟩,
    ⟨45, 0x4000000000000000000000000000000000040000⟩,
    ⟨46, 0x4000000000000000000000000000000000000000000000000000000000⟩,
    ⟨47, 0x4000000000000000000⟩,
    ⟨67, 0x400000000000000000000000000000000000000000000000000000000000⟩,
    ⟨68,
      freelyPackedNat%[
          0x40000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨69,
      freelyPackedNat%[
          0x400000000004400000000,
          0x0000040000000000000000000000000000000000004000000000000040000000
        ]⟩,
    ⟨70, 0x4000000000000000000000000⟩, ⟨71, 0x400⟩, ⟨73, 0x40000000000000000000000000000⟩,
    ⟨76, 0x40000000000000000000000000400000000000000000000000000000000000000000000⟩,
    ⟨83, 0x4000000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨100, freelyPackedNat%[
        0x400000000400,
        0x0400000000000000000000040000000000000000000040000000040004000000
      ]⟩,
    ⟨106,
      freelyPackedNat%[
          0x44000000000000000000,
          0x0000000000000000000000000000004000000000000400000000000000400000
        ]⟩,
    ⟨135, 0x400000000000000000000000000000000000000000⟩,
    ⟨139, 0x4000000000000000000000000000000000000000000000000000000⟩,
    ⟨142, 0x40000000000000000000000000000000000000000000000000000000⟩,
    ⟨145, 0x400000000000000000000000000000000000000000400000000000000000000000000⟩,
    ⟨166, 0x400000000000000000000000000000000000000⟩, ⟨167, 0x4000000000⟩,
    ⟨169, 0x4000000000000000000000000040000000000000000⟩,
    ⟨172, 0x400000000000000000000000000000000000⟩,
    ⟨179,
      freelyPackedNat%[
          0x40000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨199, 0x4000000000000000000004000000000000000⟩, ⟨200, 0x40000000000000000000000000⟩,
    ⟨205, 0x400000000000⟩,
    ⟨207, 0x40000000000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨212,
      freelyPackedNat%[
          0x4000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨233, 0x400000000000000000000000⟩,
    ⟨238, 0x4000000000000000000000000000000000000000000000000⟩,
    ⟨269, 0x4000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨271,
      freelyPackedNat%[
          0x4000000000000000000000,
          0x0000000000000000040000000000000000000000000000000000000000000000
        ]⟩,
    ⟨300, 0x4⟩, ⟨304, 0x40000000000000000000000000000000000400000000000000⟩,
    ⟨370, 0x400000000000000000000000000000000000000000000000⟩,
    ⟨376,
      freelyPackedNat%[
          0x40000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨400, 0x400000000000000000000000000000000000000000000000000000000⟩,
    ⟨438, 0x400000000000000000000000000000000000000000000000000000⟩,
    ⟨601, 0x40000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨607, 0x4000000000000⟩]
private def candidate27BinaryMask677Rows (r : Fin 364) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27BinaryMask677Masks r.val)
private def candidate27BinaryMask677Tail :=
  periodicSquarefreeChoiceTail (P := 364) (by decide)
    (fun _ : Fin 1 ↦ candidate27BinaryMask677Option0) candidate27BinaryMask677Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27NaturalWord364D182D4Required.testBit r.val = true :=
        by
        rw [candidate27NaturalWord364D182D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourPairShiftMasks (by decide) candidate27NaturalWord364D182D4Criterion
          85 32
          (fun v ↦ by simpa only [one_mul] using candidate27NaturalWord364D182D4Values v)
          candidate27BinaryMask677Masks (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) r hr
      exact hg)

private def candidate27BinaryMask677Quartic : SplitBinaryQuartic :=
  ⟨-1, 0, -1, -5, 5, -8, 29⟩
private def candidate27BinaryMask677Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (-1, 1), (3, 0), (4, 1), (4, 0), (2, 2),
    (3, 2), (-3, 1), (0, 2), (5, 0), (-1, 2), (-4, 1), (-2, 2), (6, 0), (2, 3), (7, 2),
    (7, 0), (6, 3)]

theorem candidate27BinaryMask677_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 677).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 677) (B :=
        candidate27BinaryMask677Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryMask677Quartic candidate27BinaryMask677Tail
      sharedBinaryWindowBasisR512 81685 15 candidate27BinaryMask677Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27BinaryMask677Masks
      (fun w ↦ max (85 * (w / 32) ^ 2) (85 * (w % 32) ^ 2)) 81685 (by decide)
      (by decide +kernel) r.val

end Freely290
