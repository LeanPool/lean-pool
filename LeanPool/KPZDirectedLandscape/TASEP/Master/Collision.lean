/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import Mathlib.Probability.ConditionalProbability

/-! Updating a configuration coordinate updates the corresponding reversed row
in the Schütz matrix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The matrix defining the Schütz determinant in increasing spatial order. -/
noncomputable def schutzMasterMatrix {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev)

open Classical in
theorem schutzMasterMatrix_update {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) (i : Fin N) (a : ℤ) :
    schutzMasterMatrix t y (Function.update x i a) =
      (schutzMasterMatrix t y x).updateRow i.rev
        (fun j => schutzF ((i.rev.val : ℤ) - j.val) t (a - y.val j.rev)) := by
  ext k j
  by_cases hk : k = i.rev
  · subst k
    simp only [Matrix.updateRow_self, schutzMasterMatrix, Fin.rev_rev, Function.update_self]
  · have hrev : k.rev ≠ i := Fin.rev_ne_iff.mpr hk
    rw [Matrix.updateRow_ne hk]
    simp only [schutzMasterMatrix, Function.update_of_ne hrev]

end KPZDirectedLandscape.TASEP
