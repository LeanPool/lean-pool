/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Kernel

/-! # Action of the interval kernel on eigenfunctions and the semigroup identity -/

@[expose] public section

open MeasureTheory Set Real

namespace LiYau.Interval

theorem kernel_mode {t : ℝ} (ht : 0 < t) (x : X) (m : ℕ) :
    (∫ y : X, kernel t x y * cosine m y) = wave m t x := by
  rw [kernel_integral ht x (show Continuous (fun y : X => cosine m y) by unfold cosine; fun_prop)]
  rw [tsum_eq_single m]
  · rw [← mode_mass,mode_norm]
    unfold weight
    split <;> ring
  intro n hn
  rw [← mode_mass,mode_orthogonal hn,mul_zero]

theorem kernel_mass {t : ℝ} (ht : 0 < t) (x : X) :
    (∫ y, kernel t x y) = 1 := by
  simpa [wave,cosine,decay,rate,freq] using kernel_mode ht x 0

theorem kernel_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : X) :
    (∫ z, kernel s x z * kernel t z y) = kernel (s+t) x y := by
  have e : (fun z => kernel t z y) = kernel t y := funext fun z => kernel_symm t z y
  simp_rw [show ∀ z, kernel t z y = kernel t y z from fun z => congrFun e z]
  rw [kernel_integral hs x (kernel_slice ht y)]
  apply tsum_congr
  intro n
  have h : (∫ z : X, cosine n z * kernel t y z) = wave n t y := by
    simp_rw [mul_comm (cosine n _) _]
    exact kernel_mode ht y n
  rw [h]
  unfold term wave
  rw [decay_add]
  ring

theorem kernel_finite {t : ℝ} (ht : 0 < t) (x : X) (S : Finset ℕ) (a : ℕ → ℝ) :
    (∫ y : X, kernel t x y * ∑ n ∈ S, a n * cosine n y) = ∑ n ∈ S, a n * wave n t x := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n _
    simp_rw [mul_left_comm (kernel t x _) (a n),integral_const_mul,kernel_mode ht x]
  intro n _
  have hc : Continuous (fun y : X => kernel t x y * (a n * cosine n y)) :=
    (kernel_slice ht x).mul (by unfold cosine; fun_prop)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end LiYau.Interval
