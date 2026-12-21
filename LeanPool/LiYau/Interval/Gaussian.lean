/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import LeanPool.LiYau.Interval.Kernel

/-! # Poisson summation at period two for the Neumann kernel -/

@[expose] public section

open Real MeasureTheory

namespace LiYau.Interval
noncomputable section

/-- One Gaussian term in the spatially periodized heat kernel. -/
def imageTerm (t z : ℝ) (n : ℤ) := exp (-((n:ℝ) + z/2)^2 / t)

/-- The Neumann kernel represented by the sum of Gaussian images. -/
def imageSum (t z : ℝ) := (1 / (2 * √(π*t))) * ∑' n : ℤ, imageTerm t z n

/-- The lattice exponential used to compute Fourier coefficients of the image sum. -/
def harmonic (t z : ℝ) (n : ℤ) :=
  exp (-((n:ℝ)*π)^2 * t) * cos ((n:ℝ)*π*z)

private lemma gaussian_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => exp (-((n:ℝ)*π)^2 * t)) := by
  have h : Summable (decay · t) :=
    (summable_geometric_of_lt_one (exp_pos (-t)).le
      (exp_lt_one_iff.mpr (by linarith))).of_nonneg_of_le
        (fun _ => (exp_pos _).le) (fun n => decay_bound n ht le_rfl)
  rw [summable_int_iff_summable_nat_and_neg]
  unfold decay rate freq at h
  simp only [neg_mul] at h
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul,neg_sq]
  exact ⟨h,h⟩

theorem image_summable {t : ℝ} (ht : 0 < t) (z : ℝ) : Summable (imageTerm t z) := by
  refine Summable.of_nonneg_of_le (fun n => (exp_pos _).le) ?_
    ((gaussian_summable (show 0 < 1 / (2 * π^2 * t) by positivity)).mul_left
      (exp ((z/2)^2 / t)))
  intro n
  unfold imageTerm
  rw [← exp_add,exp_le_exp]
  rw [show -((n:ℝ)*π)^2 * (1 / (2 * π^2 * t)) = -((n:ℝ)^2/2)/t by
    field_simp,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ) + z)]) ht.le

theorem image_lower {t : ℝ} (ht : 0 < t) (z : ℝ) (k : ℤ) :
    (1 / (2 * √(π*t))) * imageTerm t z k ≤ imageSum t z := by
  exact mul_le_mul_of_nonneg_left ((image_summable ht z).le_tsum k
    (fun _ _ => (exp_pos _).le)) (by positivity)

theorem image_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < imageSum t z :=
  lt_of_lt_of_le (mul_pos (by positivity) (exp_pos _)) (image_lower ht z 0)

private def phase (t z : ℝ) (n : ℤ) : ℂ :=
  ((-((n:ℝ)*π)^2 * t : ℝ) : ℂ) + ((-(n:ℝ)*π*z : ℝ) : ℂ) * Complex.I

private lemma phase_summable {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Summable (fun n => Complex.exp (phase t z n)) := by
  apply (gaussian_summable ht).of_norm_bounded
  intro n
  rw [Complex.norm_exp, phase, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

theorem harmonic_summable {t : ℝ} (ht : 0 < t) (z : ℝ) : Summable (harmonic t z) := by
  apply (gaussian_summable ht).of_norm_bounded
  intro n
  rw [harmonic,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

theorem gaussian_identity {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∑' n : ℤ, harmonic t z n) = 2 * imageSum t z := by
  have ha : 0 < π*t := by positivity
  have h := Complex.tsum_exp_neg_quadratic
    (show 0 < ((π*t : ℝ) : ℂ).re by simpa using ha) (-Complex.I * z / 2)
  have he : (∑' n : ℤ, Complex.exp (phase t z n)) =
      ((1 / √(π*t) * ∑' n : ℤ, imageTerm t z n : ℝ) : ℂ) := by
    rw [sqrt_eq_rpow,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_cpow ha.le,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      Complex.ofReal_tsum]
    refine Eq.trans (tsum_congr ?_) (h.trans ?_)
    · intro n
      apply congrArg Complex.exp
      unfold phase
      push_cast
      ring
    apply congrArg (fun w : ℂ => 1 / ((π*t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * w)
    apply tsum_congr
    intro n
    unfold imageTerm
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    have e : Complex.I * (-Complex.I * (z:ℂ) / 2) = z / 2 := by
      rw [show Complex.I * (-Complex.I * (z:ℂ) / 2) = -Complex.I^2 * z / 2 by ring,
        Complex.I_sq]
      ring
    rw [e]
    push_cast
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  have hr := congrArg Complex.re he
  rw [Complex.re_tsum (phase_summable ht z),Complex.ofReal_re] at hr
  refine Eq.trans (tsum_congr ?_) (hr.trans ?_)
  · intro n
    rw [Complex.exp_re,phase,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add,
      neg_mul,neg_mul,neg_mul,cos_neg]
    simp only [harmonic,neg_mul]
  unfold imageSum
  ring

end
end LiYau.Interval
