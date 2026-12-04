/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27BinaryInitialR32From113
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27RadicalWord260D130D4
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourCyclicTail
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 113

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary113Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (3, 6, 33)
private def candidate27ShortBinary113Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary113Code) 260 :=
  candidate27OrdinaryOption candidate27RadicalWord260D130D4Criterion (by decide) 224
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27ShortBinary113Code (d :=
          224) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27ShortBinary113Tail :
    PeriodicShiftTailRepresentation candidate27BinaryInitial113C.matrix :=
  detSeventyFourCyclicOrdinaryTail (by decide) candidate27RadicalWord260D130D4Criterion
    224 253 872 candidate27RadicalWord260D130D4Doubled
    candidate27RadicalWord260D130D4Required (by decide +kernel)
    (fun r ↦ candidate27RadicalWord260D130D4Values ⟨r.val, by omega⟩)
    (by
      intro r hs
      rw [candidate27RadicalWord260D130D4Guard]
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simp only [decide_eq_true h2])
    candidate27ShortBinary113Option0
    (by
      intro w n
      simp only [candidate27ShortBinary113Option0, candidate27OrdinaryOption,
        DetSeventyFourLocalCriterion.radical, Bool.true_and, Nat.cast_one, mul_one])
    [1, 3, 2, 4, 5, 12, 6, 11] (by decide +kernel) (by decide +kernel)

theorem candidate27ShortBinary113_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 113).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 113) (B :=
        candidate27BinaryInitial113C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial113C candidate27ShortBinary113Tail
      sharedBinaryWindowBasisR32 872 8 candidate27BinaryInitial113Pairs
      splitPrimeWindowExceptions (fun _ ↦ le_rfl)
      (fun e he _ ↦ splitPrimeWindowException_mem e he) candidate27BinaryInitial113Checked
      hc f he

end Freely290
