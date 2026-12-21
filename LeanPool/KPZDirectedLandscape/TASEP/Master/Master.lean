/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Time
import Mathlib.Probability.ConditionalProbability

/-! Continuity of the Schütz determinant up to and including zero time. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem continuous_schutzDet {N : ℕ} (y : Config N) (x : Fin N → ℤ) :
    Continuous (fun t : ℝ≥0 => schutzDet t y x) := by
  let A (t : ℝ≥0) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
    schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev)
  change Continuous (fun t => (A t).det)
  simp_rw [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ =>
      continuous_schutzF ((σ i).val - (i.val : ℤ)) (x (σ i).rev - y.val i.rev))

end KPZDirectedLandscape.TASEP
