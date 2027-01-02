/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Sinusoids

/-!
# Superposing sinusoidal components

An integer common period always survives addition. Minimality needs a separate
argument because components of general periodic sequences can cancel. For a
pair of unit complex tones we prove the converse using two consecutive samples.
-/

@[expose] public section

namespace SignalProcessingLib

open Real

variable {V : Type*} {x : DTSignal V} {p : ℤ}

/-- Every integer period is a multiple of the fundamental period, including
negative periods and zero. -/
theorem FundamentalPeriod.periodic_iff_dvd (hp : FundamentalPeriod x p) (N : ℤ) :
    Function.Periodic x N ↔ p ∣ N := by
  constructor
  · intro hn
    have hmod : Function.Periodic x (N % p) := by
      intro n
      rw [Int.emod_def, mul_comm p, ← add_sub_assoc]
      exact ((hp.2.1.zsmul (N / p)).sub_eq (n + N)).trans (hn n)
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    have hpos := lt_of_le_of_ne (Int.emod_nonneg N hp.1.ne') (Ne.symm hne)
    exact (Int.emod_lt_of_pos N hp.1).not_ge (hp.2.2 _ hpos hmod)
  · rintro ⟨k, rfl⟩
    rw [mul_comm]
    exact hp.2.1.zsmul k

theorem dtTone_zpow (Ω : ℝ) (n : ℤ) : dtTone Ω n = dtTone Ω 1 ^ n := by
  simp only [dtTone, ctTone, Int.cast_one, mul_one, ← Complex.exp_intCast_mul,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

theorem periodic_dtTone_sum_iff (Ω ν : ℝ) (N : ℤ) :
    Function.Periodic (dtTone Ω + dtTone ν) N ↔
      Function.Periodic (dtTone Ω) N ∧ Function.Periodic (dtTone ν) N := by
  constructor
  · intro hp
    have left (n : ℤ) : dtTone Ω (n + N) = dtTone Ω n := by
      have h : dtTone Ω (n + N) + dtTone ν (n + N) = dtTone Ω n + dtTone ν n := hp n
      by_cases he : dtTone Ω 1 = dtTone ν 1
      · have hsame (m : ℤ) : dtTone ν m = dtTone Ω m := by
          rw [dtTone_zpow ν m, dtTone_zpow Ω m, he]
        rw [hsame (n + N), hsame n, ← two_mul, ← two_mul] at h
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
      · have hs := hp (n + 1)
        simp only [Pi.add_apply, add_right_comm n 1 N, dtTone_add Ω (n + N) 1,
          dtTone_add ν (n + N) 1, dtTone_add Ω n 1, dtTone_add ν n 1] at hs
        apply mul_right_cancel₀ (sub_ne_zero.mpr he)
        calc
          _ = (dtTone Ω (n + N) * dtTone Ω 1 + dtTone ν (n + N) * dtTone ν 1) -
              (dtTone Ω (n + N) + dtTone ν (n + N)) * dtTone ν 1 := by ring
          _ = _ := by rw [h, hs]; ring
    refine ⟨left, fun n => ?_⟩
    have h := hp n
    simpa only [Pi.add_apply, left n, add_right_inj] using h
  · rintro ⟨h₁, h₂⟩ n
    exact congrArg₂ (· + ·) (h₁ n) (h₂ n)

theorem dtTone_sum_periods {Ω ν : ℝ} {p q : ℤ} (h : FundamentalPeriod (dtTone Ω) p)
    (g : FundamentalPeriod (dtTone ν) q) (N : ℤ) :
    Function.Periodic (dtTone Ω + dtTone ν) N ↔ p ∣ N ∧ q ∣ N := by
  rw [periodic_dtTone_sum_iff, h.periodic_iff_dvd, g.periodic_iff_dvd]

theorem ctTone_frequency_add (ω ν t : ℝ) :
    ctTone (ω + ν) t = ctTone ω t * ctTone ν t := by
  simp only [ctTone, add_mul, Complex.ofReal_add, Complex.exp_add]

/-- Euler decomposition of a unit cosine into positive and negative frequency components. -/
theorem ctTone_symmetric_sum (ω t : ℝ) :
    ctTone ω t + ctTone (-ω) t = ((2 * cos (ω * t) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, ctTone_re, ctTone_re, neg_mul, cos_neg, two_mul]
  · rw [Complex.add_im, Complex.ofReal_im, ctTone_im, ctTone_im, neg_mul, sin_neg, add_neg_cancel]

/-- Symmetric side frequencies give a real envelope multiplying the center tone. -/
theorem ctTone_sidebands (ω ν t : ℝ) :
    ctTone (ω + ν) t + ctTone (ω - ν) t =
      ((2 * cos (ν * t) : ℝ) : ℂ) * ctTone ω t := by
  rw [sub_eq_add_neg, ctTone_frequency_add, ctTone_frequency_add, ← mul_add,
    ctTone_symmetric_sum, mul_comm]

theorem ctTone_sidebands_norm (ω ν t : ℝ) :
    ‖ctTone (ω + ν) t + ctTone (ω - ν) t‖ = 2 * |cos (ν * t)| := by
  rw [ctTone_sidebands, norm_mul, ctTone_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Joining two periodic pieces can destroy every positive period. -/
theorem cosine_sine_splice_not_periodic :
    ¬ IsPeriodic (fun t : ℝ => if t < 0 then cos t else sin t) := by
  rintro ⟨T, hT, hp⟩
  have h₁ : cos (-T) = 0 := by
    simpa only [ite_eq_left (neg_lt_zero.mpr hT), lt_self_iff_false, ↓reduceIte, sin_zero]
      using hp.neg_eq
  have h₂ : cos (2 * -T) = 0 := by
    have h := hp.sub_eq (-T)
    rw [show -T - T = 2 * -T by ring] at h
    simpa only [ite_eq_left (by linarith : 2 * -T < 0), ite_eq_left (neg_lt_zero.mpr hT),
      h₁] using h
  rw [cos_two_mul, h₁] at h₂
  norm_num at h₂

end SignalProcessingLib
