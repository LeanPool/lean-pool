/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Kernel
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints2

/-! Move the geometric powers from the boundary modes to the free factor
over the finite range in MQR (2.18). -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem discrete_sum_psi_boundary_modes {N : ℕ} (t : ℝ) (y : Config N)
    (i n : Fin N) (x : ℤ) (g : Finset.Iic n → ℝ) :
    (∑ w ∈ Finset.Ioc (y.val n) (x + i.val + 1),
      psiMode t ((i.val : ℤ) + 1) w x *
        ∑ j : Finset.Iic n, qPower (j.val.val + 1) w (y.val j.val) * g j) =
    ∑ j : Finset.Iic n, psiMode t ((i.val : ℤ) - j.val.val) (y.val j.val) x * g j := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, discrete_sum_psi_qPower_succ j.val.val t _ _ _ _ _
    (y.property.antitone (Finset.mem_Iic.mp j.property)) (by omega)]
  congr 2
  omega

end KPZDirectedLandscape.TASEP
