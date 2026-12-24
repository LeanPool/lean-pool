/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.Zero
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant3
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.ConditionalProbability

/-! On the coordinatewise reachable side, the zero-time Schütz matrix is
upper triangular with the Kronecker coefficients on the diagonal. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem schutzDet_zero_eq_prod_of_le {N : ℕ} (y x : Config N)
    (hxy : ∀ i, y.val i ≤ x.val i) :
    schutzDet 0 y x.val = ∏ i : Fin N, (if x.val i.rev = y.val i.rev then 1 else 0) := by
  let M := Matrix.of fun i j : Fin N =>
    schutzF ((i.val : ℤ) - j.val) 0 (x.val i.rev - y.val j.rev)
  have htri : M.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hidx : j.val < i.val := Fin.lt_def.mp hji
    have hgap := tasep_rev_spacing y hji.le
    have hle := hxy i.rev
    have hd : 0 < x.val i.rev - y.val j.rev := by omega
    change schutzF ((i.val : ℤ) - j.val) 0 (x.val i.rev - y.val j.rev) = 0
    rw [schutzF_time_zero_pos (by omega : 0 < (i.val : ℤ) - j.val) _,
      ite_eq_right (not_le_of_gt hd)]
  change M.det = _
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [M, Matrix.of_apply, sub_self, schutzF_time_zero_zero_mode, sub_eq_zero]

end KPZDirectedLandscape.TASEP
