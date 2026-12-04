/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27RadicalWord780D390D4
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.DetSeventyFourRadicalShiftMasks
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion390
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024
public import LeanPool.Freely290.ShiftMaskWindowBound
public import LeanPool.Freely290.SplitPrimeBinaryWindow

/-! # Candidate 27 grouped radical masks 023

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27GroupedRadical272Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (2, 15, 21)
private def candidate27GroupedRadical272Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical272Code) 780 :=
  candidate27OrdinaryOption candidate27RadicalWord780D390D4Criterion (by decide) 383
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical272Code
          (d := 383) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical272Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xece,
          0xcceceeccecceeccceeccceccccecceceececececceececcecececceceeccccec,
          0xecceeececccccecceeeecceccccceceeeccececccceececcecccecceceeccece,
          0xceceececcecccceccceeccceeccecceececceceeccceeeeceececeeceeeeccce
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x20,
          0x0202000002000020000020022000200002000000000200202020020000020202,
          0x0020000000202002000000000200020000200000200020020200002000002000,
          0x2000020000020202200002000020000000020000002000000020000200002200
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x200200002200200000000000000200200000000000000000200000,
          0x0000002002000000000000002000000000002002000000000022000000000020,
          0x0000000000200000000020000200020000000000020000000000000000000020
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x200000000000000000000000000000002000000000000200000000000,
          0x0200000020000000000000000002000000000020000000000000020000000000,
          0x0000000000002000000000000000200000000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000000000000000000000000000002000020000000000000000000000002000,
          0x0000000000020020000002020000000000000000000000000000000000000000,
          0x0020000000000000020000200000000020000200000000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x202000000000000000000000000000000000000,
          0x0000000000000000000000000000000002000000000000000000000000000000,
          0x0000000020000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨7, 0x200000000000000000000000⟩,
    ⟨9,
      freelyPackedNat%[
          0x200000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x20000000000000000000000,
          0x0000000200000000000000000000000000000000000000000000200000000000
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000020000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000020000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000200000000000000000000000000000
        ]⟩,
    ⟨65,
      freelyPackedNat%[
          0x200000000000000000,
          0x0000000000000000000000000000000000000000000000020000000000000000
        ]⟩,
    ⟨195,
      freelyPackedNat%[
          0x2000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical272Rows (r : Fin 780) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical272Masks r.val)
private def candidate27GroupedRadical272Tail :=
  periodicSquarefreeChoiceTail (P := 780) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical272Option0) candidate27GroupedRadical272Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord780D390D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord780D390D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord780D390D4Criterion 383 253 (by decide)
          candidate27RadicalWord780D390D4Values candidate27GroupedRadical272Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical272Rows, candidate27GroupedRadical272Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical272Quartic : SplitBinaryQuartic :=
  ⟨-1, -8, -1, 0, 5, -3, 29⟩
private def candidate27GroupedRadical272Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (3, 0), (2, 2),
    (1, 2), (-2, 1), (0, 2), (3, 2), (4, 1), (4, 2), (-1, 2), (4, 0), (-3, 1), (2, 3),
    (5, 1), (3, 3), (5, 2), (1, 3), (-4, 1), (5, 0)]

theorem candidate27GroupedRadical272_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 272).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 272) (B :=
        candidate27GroupedRadical272Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical272Quartic candidate27GroupedRadical272Tail
      sharedBinaryWindowBasisR1024 393611 17 candidate27GroupedRadical272Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical272Masks
      (fun w ↦ (383 * w ^ 2 + 36) / 37) 393611 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical244Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (2, 15, 20)
private def candidate27GroupedRadical244Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical244Code) 780 :=
  candidate27OrdinaryOption candidate27RadicalWord780D390D4Criterion (by decide) 353
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical244Code
          (d := 353) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical244Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xa6a,
          0x62a2ae6262a6a22eaa6a66226a62eaee26a26222a6aaa66a2a6622ea2e62e226,
          0xa66a2ae66e2e6a6ae6a66e6222e626aa626ea26a26ea2a66a2ae222aeaa6ae6a,
          0x6ae2eaae626aa6a62e2ae26e22aa626aa666a6222a26a2ee6e2a6a22aa6a66e2
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x480,
          0x884c00888c484880048088cc848c0000c80c8cc808440880c0888800808808c8,
          0x08848008808084800848808cc80888048c8048848800c0880c408c8000080084,
          0x840800008880484880840880cc0488800888088cc0880c0080c0808c00808808
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400000400000000000000000000000000000000040000440040040000,
          0x0000400000400000000000000000400000000400400400004000000000400000,
          0x0000004004000000000000000000000040004000000000000004004000000004
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x400000000000000000000000000000000000004400000000000000000000400,
          0x0000000000000000000000000000000000000000000000000000404000000000,
          0x0004000000000000400000000000000000000000004000000000040000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4,
          0x0000400000000040000000000000000000400000000000000000000000000000,
          0x4000040000000004000000000400000000000000000000000000000004000000,
          0x0000000000000000000004000040040000000000040000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x40000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000004000000000000000000040000000000000000004000000
        ]⟩,
    ⟨7, 0x40000⟩,
    ⟨9, freelyPackedNat%[
        0x400000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x400000000000000,
          0x0000000000000000000000000000000000000000000000000000000000004000,
          0x0000000000040000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨13, 0x40000000000000000000000000000000000000040000000000000000000⟩,
    ⟨15,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000040000000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x4000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000400000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨65,
      freelyPackedNat%[
          0x40000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000400000000000000000000000000000000
        ]⟩,
    ⟨195,
      freelyPackedNat%[
          0x4000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical244Rows (r : Fin 780) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical244Masks r.val)
private def candidate27GroupedRadical244Tail :=
  periodicSquarefreeChoiceTail (P := 780) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical244Option0) candidate27GroupedRadical244Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord780D390D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord780D390D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord780D390D4Criterion 353 253 (by decide)
          candidate27RadicalWord780D390D4Values candidate27GroupedRadical244Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical244Rows, candidate27GroupedRadical244Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical244Quartic : SplitBinaryQuartic :=
  ⟨-1, -8, -1, 0, 5, -4, 29⟩
private def candidate27GroupedRadical244Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (2, 2), (1, 2),
    (3, 0), (3, 2), (-2, 1), (0, 2), (4, 1), (4, 2), (-1, 2), (4, 0), (-3, 1), (3, 3),
    (5, 2), (5, 1), (4, 3), (1, 3), (-2, 2), (5, 3), (-1, 3)]

theorem candidate27GroupedRadical244_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 244).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 244) (B :=
        candidate27GroupedRadical244Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical244Quartic candidate27GroupedRadical244Tail
      sharedBinaryWindowBasisR1024 362780 17 candidate27GroupedRadical244Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical244Masks
      (fun w ↦ (353 * w ^ 2 + 36) / 37) 362780 (by decide) (by decide +kernel) r.val

end Freely290
