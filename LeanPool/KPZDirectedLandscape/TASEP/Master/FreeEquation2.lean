/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Time
import LeanPool.KPZDirectedLandscape.TASEP.Master.Collision
import LeanPool.KPZDirectedLandscape.TASEP.Master.FreeEquation
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.ConditionalProbability

/-! Schütz §2, equation (2.1). On arbitrary coordinate vectors the derivative
is the sum of the left-shift differences, in configuration-label order. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem hasDerivAt_schutzDet_free {N : ℕ} (y : Config N) (x : Fin N → ℤ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => schutzDet s.toNNReal y x)
      (∑ i : Fin N,
        (schutzDet t.toNNReal y (Function.update x i (x i - 1)) -
          schutzDet t.toNNReal y x)) t := by
  let A (s : ℝ) := schutzMasterMatrix s.toNNReal y x
  let shifted : Matrix (Fin N) (Fin N) ℝ := fun i j =>
    schutzF ((i.val : ℤ) - j.val) t.toNNReal (x i.rev - 1 - y.val j.rev)
  let B : Matrix (Fin N) (Fin N) ℝ := fun i j => shifted i j - A t i j
  have hentry (i j : Fin N) : HasDerivAt (fun s => A s i j) (B i j) t := by
    have hspace : x i.rev - y.val j.rev - 1 = x i.rev - 1 - y.val j.rev := by omega
    simpa only [B, shifted, A, schutzMasterMatrix, hspace] using
      hasDerivAt_schutzF ((i.val : ℤ) - j.val) (x i.rev - y.val j.rev) ht
  have hrow (i : Fin N) : ((A t).updateRow i (B i)).det =
      schutzDet t.toNNReal y (Function.update x i.rev (x i.rev - 1)) -
        schutzDet t.toNNReal y x := by
    have h : B i + A t i = shifted i := by
      funext j
      exact sub_add_cancel _ _
    change _ = (schutzMasterMatrix t.toNNReal y
      (Function.update x i.rev (x i.rev - 1))).det - (A t).det
    rw [schutzMasterMatrix_update]
    simp only [Fin.rev_rev]
    change _ = ((A t).updateRow i (shifted i)).det - (A t).det
    rw [← h, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_sub_cancel_right]
  have hderiv := hasDerivAt_tasep_det_rows A B t hentry
  simp_rw [hrow] at hderiv
  let f (i : Fin N) :=
    schutzDet t.toNNReal y (Function.update x i (x i - 1)) - schutzDet t.toNNReal y x
  change HasDerivAt (fun s => (A s).det) (∑ i, f i) t
  rw [← Equiv.sum_comp Fin.revPerm f]
  exact hderiv

end KPZDirectedLandscape.TASEP
