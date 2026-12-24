/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Spatial
import LeanPool.KPZDirectedLandscape.TASEP.Master.Collision
import Mathlib.Probability.ConditionalProbability

/-! Schütz §2, equation (2.2). When a left shift collides with the next
particle, the change to its row equals the neighboring row. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutzDet_left_collision {N : ℕ} (t : ℝ≥0) (y : Config N)
    (x : Fin N → ℤ) {i j : Fin N} (hij : i.val + 1 = j.val)
    (hgap : x i - 1 = x j) :
    schutzDet t y (Function.update x i (x i - 1)) = schutzDet t y x := by
  change (schutzMasterMatrix t y (Function.update x i (x i - 1))).det =
    (schutzMasterMatrix t y x).det
  rw [schutzMasterMatrix_update]
  let A := schutzMasterMatrix t y x
  have hrev : (i.rev.val : ℤ) - 1 = j.rev.val := by
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  have hne : i.rev ≠ j.rev := by
    intro heq
    have h := Fin.rev_inj.mp heq
    subst j
    omega
  have hrow :
      (fun k : Fin N => schutzF ((i.rev.val : ℤ) - k.val) t (x i - 1 - y.val k.rev)) =
        A i.rev + A j.rev := by
    funext k
    change _ = schutzF ((i.rev.val : ℤ) - k.val) t (x i.rev.rev - y.val k.rev) +
      schutzF ((j.rev.val : ℤ) - k.val) t (x j.rev.rev - y.val k.rev)
    rw [Fin.rev_rev, Fin.rev_rev]
    have hindex : (i.rev.val : ℤ) - k.val - 1 = (j.rev.val : ℤ) - k.val := by omega
    have hspace : x i - 1 - y.val k.rev + 1 = x i - y.val k.rev := by omega
    have h := schutzF_sub_succ ((i.rev.val : ℤ) - k.val) t (x i - 1 - y.val k.rev)
    rw [hindex, hspace, hgap] at h
    rw [hgap]
    exact sub_eq_iff_eq_add'.mp h
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_eq_zero hne.symm, add_zero]

end KPZDirectedLandscape.TASEP
