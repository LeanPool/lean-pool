/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.NewtonConvolution
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Apply the signed Poisson Newton moment to each boundary mode in MQR (2.17). -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem discrete_hasSum_boundaryKernel_mul_rKernel {N : ℕ} (t : ℝ) (y : Config N)
    (n : Fin N) (x z : ℤ) :
    HasSum (fun w : ℤ => boundaryKernel y n x w * rKernel (-t) w z)
      (∑ j : Finset.Iic n, qPower (j.val.val + 1) x (y.val j.val) *
        phiMode t y n j.val (Finset.mem_Iic.mp j.property) z) := by
  refine (hasSum_sum (s := Finset.univ) (fun (j : Finset.Iic n) _ =>
    (phi_mode_hasSum_rKernel t y n j.val (Finset.mem_Iic.mp j.property) z).mul_left
      (qPower (j.val.val + 1) x (y.val j.val)))).congr_fun fun w => ?_
  rw [boundaryKernel, Finset.sum_subtype (Finset.Iic n) (fun _ => Iff.rfl), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end KPZDirectedLandscape.TASEP
