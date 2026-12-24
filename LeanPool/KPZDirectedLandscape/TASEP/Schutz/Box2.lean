/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Schutz.Box
public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Support2
import LeanPool.KPZDirectedLandscape.TASEP.Law.Support

/-! A predecessor below the displacement box contributes zero on both sides.
Every predecessor still in the box is covered by the induction hypothesis. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutz_eq_of_coordinate_lt {N : ℕ} (y x : Config N) (i : Fin N)
    (hi : x.val i < y.val i) (t : ℝ≥0) : (law t y).real {x} = schutzDet t y x.val :=
  (law_real_singleton_eq_zero_of_lt t y x i hi).trans (schutzDet_eq_zero_of_lt t y x i hi).symm

open Classical in
theorem schutz_eq_at_predecessor {N : ℕ} (y x : Config N)
    (ih : ∀ z : Config N, schutzDisplacement y z < schutzDisplacement y x → ∀ t : ℝ≥0,
      (law t y).real {z} = schutzDet t y z.val)
    (i : Fin N) (hmoved : attemptLeft x i ≠ x) (t : ℝ≥0) :
    (law t y).real {attemptLeft x i} = schutzDet t y (attemptLeft x i).val := by
  by_cases hreach : ∀ j, y.val j ≤ (attemptLeft x i).val j
  · have hstep := schutz_displacement_attemptLeft_add_one y x i hmoved hreach
    exact ih (attemptLeft x i) (by omega) t
  · obtain ⟨j, hj⟩ := not_forall.mp hreach
    exact schutz_eq_of_coordinate_lt y (attemptLeft x i) j (lt_of_not_ge hj) t

end KPZDirectedLandscape.TASEP
