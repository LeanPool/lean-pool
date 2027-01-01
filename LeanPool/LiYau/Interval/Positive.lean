/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Gaussian

/-! # Reflected Gaussian formula and strict positivity on the closed interval -/

@[expose] public section

open Real MeasureTheory

namespace LiYau.Interval

private lemma even_sum {f : ℤ → ℝ} (hf : Summable f) (he : ∀ n, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' n : ℕ, f (↑n + 1) := by
  have hp := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hn : Summable (fun n : ℕ => f (-(↑n + 1))) := by
    simpa only [he,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  rw [tsum_of_nat_of_neg_add_one hp hn,hp.tsum_eq_zero_add]
  simp only [he,Nat.cast_add,Nat.cast_one]
  ring_nf

/-- Two families of images, corresponding to translation and reflection. -/
theorem kernel_images {t : ℝ} (ht : 0 < t) (x y : X) :
    kernel t x y = imageSum t (x-y) + imageSum t (x+y) := by
  let f := fun n : ℤ => harmonic t (x-y) n + harmonic t (x+y) n
  have hsub := harmonic_summable ht (x-y)
  have hadd := harmonic_summable ht (x+y)
  have hf : Summable f := hsub.add hadd
  have hs : (∑' n, f n) = 2 * (imageSum t (x-y) + imageSum t (x+y)) := by
    unfold f
    rw [hsub.tsum_add hadd,gaussian_identity ht,gaussian_identity ht,mul_add]
  have he (n : ℤ) : f (-n) = f n := by
    simp only [f,harmonic,Int.cast_neg,neg_mul,neg_sq,cos_neg]
  have h0 : f 0 = 2 := by norm_num [f,harmonic]
  have h1 (n : ℕ) : f (↑n + 1) = term (n+1) t x y := by
    simp only [f,harmonic,Int.cast_add,Int.cast_natCast,Int.cast_one,term,weight,
      Nat.succ_ne_zero,ite_false,wave,decay,rate,cosine,freq,Nat.cast_add,Nat.cast_one,
      mul_sub,mul_add,cos_sub,cos_add]
    ring_nf
  rw [even_sum hf he,h0] at hs
  simp_rw [h1] at hs
  have hz : term 0 t x y = 1 := by simp [term,weight,wave,decay,rate,cosine,freq]
  rw [kernel,(kernel_summable ht x y).tsum_eq_zero_add,hz]
  linarith

/-- The direct image alone gives the free heat kernel as a lower bound. -/
theorem kernel_gaussian_lower {t : ℝ} (ht : 0 < t) (x y : X) :
    exp (-((x:ℝ)-y)^2 / (4*t)) / (2 * √(π*t)) ≤ kernel t x y := by
  rw [kernel_images ht]
  refine le_trans ?_ (le_add_of_le_of_nonneg (image_lower ht (x-y) 0) (image_pos ht (x+y)).le)
  simp only [imageTerm,Int.cast_zero,zero_add]
  rw [show -(((x:ℝ)-y)/2)^2 / t = -((x:ℝ)-y)^2 / (4*t) by ring_nf]
  exact le_of_eq (by ring_nf)

theorem kernel_pos {t : ℝ} (ht : 0 < t) (x y : X) : 0 < kernel t x y :=
  lt_of_lt_of_le (by positivity) (kernel_gaussian_lower ht x y)

/-- Uniform in both endpoints without a compactness argument. -/
theorem kernel_uniform_lower {t : ℝ} (ht : 0 < t) (x y : X) :
    exp (-1 / (4*t)) / (2 * √(π*t)) ≤ kernel t x y := by
  have hd : ((x:ℝ)-y)^2 ≤ 1 := by
    have h1 : (x:ℝ) - y ≤ 1 := by linarith [x.property.2,y.property.1]
    have h2 : -1 ≤ (x:ℝ) - y := by linarith [x.property.1,y.property.2]
    nlinarith
  exact le_trans (div_le_div_of_nonneg_right (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hd) (by positivity))) (by positivity))
      (kernel_gaussian_lower ht x y)

end LiYau.Interval
