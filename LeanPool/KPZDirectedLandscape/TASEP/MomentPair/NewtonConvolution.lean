/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Moments
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! The integer-indexed convolution in MQR (2.15), with absolute convergence. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The nonzero part of the one-sided integer sum is parameterized by natural offsets. -/
theorem phi_hasSum_of_nat_offset {f : ℤ → ℝ} {a : ℝ} (z : ℤ)
    (hzero : ∀ w < z, f w = 0) (h : HasSum (fun m : ℕ => f (z + m)) a) :
    HasSum f a := by
  let g : ℕ → ℤ := fun m => z + m
  have hg : Function.Injective g := fun m n heq => by
    change z + (m : ℤ) = z + (n : ℤ) at heq
    omega
  apply (hg.hasSum_iff (f := f) (a := a) ?_).mp h
  intro w hw
  apply hzero w
  by_contra! hzw
  have hn : ((w - z).toNat : ℤ) = w - z := Int.toNat_of_nonneg (by omega)
  exact hw ⟨(w - z).toNat, by change z + ((w - z).toNat : ℤ) = w; omega⟩

private theorem phi_rKernel_weight (t : ℝ) (w z : ℤ) (b : ℝ) :
    rKernel t w z * (2 : ℝ) ^ w * b = (2 : ℝ) ^ z * (poissonCoeff t (w - z) * b) := by
  unfold rKernel
  rw [mul_right_comm _ (poissonCoeff t (w - z)), ← zpow_add₀ two_ne_zero,
    sub_add_cancel, mul_assoc]

/-- The signed convolution realizes the mode as an absolutely convergent sum. -/
theorem phi_mode_hasSum_rKernel {N : ℕ} (t : ℝ) (y : Config N) (n j : Fin N)
    (hj : j ≤ n) (z : ℤ) :
    HasSum (fun w : ℤ => rKernel (-t) w z * (2 : ℝ) ^ w *
      boundaryPolynomial ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) w)
      (phiMode t y n j hj z) := by
  obtain ⟨p, hp, heval⟩ := phi_boundary_polynomial_degree y n j
  rw [phiMode, funext heval]
  simp only [phi_rKernel_weight]
  refine phi_hasSum_of_nat_offset z ?_ ?_
  · intro w hw
    rw [poissonCoeff, ite_eq_right (by omega), zero_mul, mul_zero]
  · have hs := (hasSum_newtonPoisson p _ hp (-t) z).1.mul_left ((2 : ℝ) ^ z)
    refine hs.congr_fun fun m => ?_
    rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]

end KPZDirectedLandscape.TASEP
