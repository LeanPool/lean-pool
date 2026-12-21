/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Schutz.Box2
import LeanPool.KPZDirectedLandscape.TASEP.Schutz.Uniqueness

/-! The finite-particle Schütz transition formula, by strong induction on total
coordinate displacement above the initial configuration.

This identifies the solution in Schütz §2 (2.15), BFPS Lemma 3.1, and MQR (2.2). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem schutz_law_eq_det {N : ℕ} (y : Config N) (n : ℕ) :
    ∀ x : Config N, schutzDisplacement y x = n → ∀ t : ℝ≥0,
      (law t y).real {x} = schutzDet t y x.val := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hdisp t
    by_cases hreach : ∀ i, y.val i ≤ x.val i
    · apply schutz_eq_of_predecessor_eq y x _ t
      apply schutz_eq_at_predecessor y x
      intro z hz
      exact ih (schutzDisplacement y z) (hdisp ▸ hz) z rfl
    · obtain ⟨i, hi⟩ := not_forall.mp hreach
      exact schutz_eq_of_coordinate_lt y x i (lt_of_not_ge hi) t

open Classical in
theorem schutz_transition {N : ℕ} (t : ℝ≥0) (y x : Config N) :
    (law t y).real {x} =
      Matrix.det (fun i j : Fin N =>
        schutzF ((i.val : ℤ) - j.val) t (x.val i.rev - y.val j.rev)) :=
  schutz_law_eq_det y (schutzDisplacement y x) x rfl t

end KPZDirectedLandscape.TASEP
