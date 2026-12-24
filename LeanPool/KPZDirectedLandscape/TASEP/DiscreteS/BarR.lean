/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.PsiR.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail
import LeanPool.KPZDirectedLandscape.TASEP.MomentPair.NewtonConvolution
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Ring

/-! The bar-S convolution, computed by the signed Poisson Newton moment. -/

public section

open Set Filter
open scoped BigOperators Topology fwdDiff

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem discrete_bar_reflect (d : ℤ) (k : ℕ) :
    polyChoose d k = (-1 : ℝ) ^ k * polyChoose ((k : ℤ) - 1 - d) k := by
  simp only [polyChoose, ← mul_div_assoc]
  congr 1
  calc
    (∏ i ∈ Finset.range k, ((d : ℝ) - i)) =
        ∏ i ∈ Finset.range k, ((d : ℝ) - ((k - 1 - i : ℕ) : ℝ)) :=
      (Finset.prod_range_reflect (fun i : ℕ => (d : ℝ) - i) k).symm
    _ = ∏ i ∈ Finset.range k, (-1 : ℝ) * ((((k : ℤ) - 1 - d : ℤ) : ℝ) - i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have h : i < k := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

open Classical in
private theorem discrete_bar_fwdDiff (b : ℤ) (k j : ℕ) (hj : j ≤ k) :
    Δ_[(1 : ℤ)]^[j] (fun u : ℤ => polyChoose (b + u) k) =
      fun u : ℤ => polyChoose (b + u) (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    funext u
    rw [fwdDiff, show b + (u + 1) = b + u + 1 by omega,
      show k - j = (k - (j + 1)) + 1 by omega, polyChoose_pascal, add_sub_cancel_left]

open Classical in
private theorem discrete_bar_newton_coefficient (c : ℤ) (k j : ℕ) (hj : j ≤ k) :
    (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) *
      polyChoose ((i : ℤ) + c) k) =
      polyChoose c (k - j) := by
  have h := congrFun (discrete_bar_fwdDiff c k j hj) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa only [nsmul_one, zero_add, add_zero, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, add_comm c] using h

open Classical in
private theorem discrete_bar_moment (t : ℝ) (c : ℤ) (k : ℕ) :
    (-1 : ℝ) ^ k * newtonPoisson k (-t) (fun u : ℤ => polyChoose (u + c) k) 0 =
      Real.exp t * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * polyChoose c j * poissonCoeff t ((k : ℤ) - j) := by
  rw [newtonPoisson, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
  simp only [zero_add, Nat.add_sub_cancel]
  rw [discrete_bar_newton_coefficient c k (k - j) (Nat.sub_le _ _),
    Nat.sub_sub_self hj', poissonCoeff, ite_eq_left (by omega), ← Int.ofNat_sub hj',
    Int.toNat_natCast, neg_pow t, Real.exp_neg]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ j := by
    rw [← pow_add, show k + (k - j) = j + (k - j) * 2 by omega, pow_add,
      Nat.mul_comm (k - j) 2, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - j)) *
        (t ^ (k - j) / ((k - j).factorial : ℝ) * polyChoose c j) := by ring
    _ = _ := by
      rw [hsign]
      field_simp [Real.exp_ne_zero]

open Classical in
theorem hasSum_qBar_mul_rKernel (t : ℝ) (n : ℕ+) (x z : ℤ) :
    HasSum (fun w : ℤ => qBar n x w * rKernel (-t) w z)
      (Real.exp (t / 2) * discreteSBar t n x z) := by
  let k := n.val - 1
  let c := z - x + (n.val : ℤ) - 1
  have hn : 0 < n.val := n.property
  have hk : k + 1 = n.val := by omega
  have hki : (k : ℤ) = (n.val : ℤ) - 1 := Int.ofNat_sub (by omega)
  have hc (m : ℕ) : (k : ℤ) - 1 - (x - (z + m) - 1) = m + c := by
    dsimp [c]
    omega
  have hexp : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, show t / 2 + t / 2 = t by ring]
  apply phi_hasSum_of_nat_offset z
  · intro w hw
    rw [rKernel, poissonCoeff, ite_eq_right (by omega), mul_zero, mul_zero]
  · have hs := ((hasSum_schutzF_full_moment k (-t) c).mul_left ((-1 : ℝ) ^ k)).mul_left
      ((2 : ℝ) ^ (z - x))
    rw [discrete_bar_moment, hk, hki] at hs
    simp only [discreteSBar, mul_assoc]
    rw [← mul_assoc (Real.exp (t / 2)) (Real.exp (t / 2)), hexp, mul_left_comm (Real.exp t)]
    simp only [mul_assoc] at hs
    refine hs.congr_fun fun m => ?_
    simp only [qBar, rKernel]
    rw [show z + (m : ℤ) - z = m by omega, discrete_bar_reflect (x - (z + m) - 1) k, hc,
      mul_mul_mul_comm, ← zpow_add₀ two_ne_zero,
      show z + (m : ℤ) - x + (z - (z + m)) = z - x by omega]
    ring

end KPZDirectedLandscape.TASEP
