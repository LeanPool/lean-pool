/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# Coordinate support of the finite TASEP law

Every attempt preserves or increases each coordinate. Induction over the
attempt list excludes a terminal configuration below the starting
configuration in any coordinate.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem coordinate_le_attempt {N : ℕ} (y : Config N) (j i : Fin N) :
    y.val i ≤ (attempt y j).val i := by
  dsimp only [attempt]
  split
  · by_cases hij : i = j
    · subst i
      simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hij, le_refl]
  · exact le_rfl

open Classical in
private theorem coordinate_le_foldl_attempt {N : ℕ} (y : Config N) (labels : List (Fin N))
    (i : Fin N) : y.val i ≤ (labels.foldl attempt y).val i := by
  induction labels generalizing y with
  | nil => exact le_rfl
  | cons j labels ih =>
    exact (coordinate_le_attempt y j i).trans (ih (attempt y j))

open Classical in
theorem law_real_singleton_eq_zero_of_lt {N : ℕ} (t : ℝ≥0) (y x : Config N)
    (i : Fin N) (hi : x.val i < y.val i) : (law t y).real {x} = 0 := by
  rw [measureReal_def]
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hpreimage (k : ℕ) :
      (fun labels : Fin k → Fin N => (List.ofFn labels).foldl attempt y) ⁻¹'
        ({x} : Set (Config N)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro labels hlabels
    have hterminal : (List.ofFn labels).foldl attempt y = x := Set.mem_singleton_iff.mp hlabels
    have hle := coordinate_le_foldl_attempt y (List.ofFn labels) i
    rw [hterminal] at hle
    exact hi.not_ge hle
  rw [law_apply_of_pos hN t y (measurableSet_singleton x)]
  simp only [hpreimage, measure_empty, mul_zero, tsum_zero, ENNReal.toReal_zero]

end KPZDirectedLandscape.TASEP
