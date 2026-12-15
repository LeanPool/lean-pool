/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27NaturalWord1820D910D4
public import LeanPool.Freely290.DetSeventyFourCyclicPair
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.Candidate27LargeSlice642Initial

/-! # Candidate 27 cyclic pair 642

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27CyclicPair642Tail :
    PeriodicShiftTailRepresentation candidate27LargeSlice642C.matrix :=
  detSeventyFourCyclicPairTail (by decide) candidate27NaturalWord1820D910D4Criterion 81
    256 3080025 candidate27NaturalWord1820D910D4Doubled
    candidate27NaturalWord1820D910D4Required
    ![![1, 0, 0, 5], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]] (by decide +kernel)
    (fun r ↦ by
      simpa only [one_mul] using candidate27NaturalWord1820D910D4Values ⟨r.val, by omega⟩)
    (by
      intro r hs
      rw [candidate27NaturalWord1820D910D4Guard]
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simp only [decide_eq_true h2])
    [130, 2831, 270, 1288, 3380, 778, 521, 6695, 774, 1290, 262, 517, 2572, 65, 195, 259,
      271, 16770, 16835, 33475]
    (by decide +kernel) (by decide +kernel)

theorem candidate27CyclicPair642_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 642).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 642) (B :=
        candidate27LargeSlice642C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_bounded_slices
      candidate27CyclicPair642Tail 3080025 1048576 3 (by decide) (by decide)
      (fun _ ↦ le_rfl) _ hc f he
  intro k j hj hn hs hx
  exact candidate27LargeSlice642Finite k j hn hj hs (fun h ↦ by contradiction) hx

end Freely290
