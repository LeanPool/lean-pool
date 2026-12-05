/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Recover the continuous line representative from its distributional derivative. -/

@[expose] public section

open MeasureTheory Set Function
open scoped ContDiff Interval

namespace C187

private theorem exists_smooth_test_primitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hi : ∫ t, q t = 0) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ deriv p = q := by
  obtain ⟨R, hR, hsub⟩ := hc.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hI : tsupport q ⊆ Ioo (-R) R := by
    simpa [Real.ball_eq_Ioo] using hsub
  let p : ℝ → ℝ := fun b => ∫ t in -R..b, q t
  have hp : deriv p = q := funext fun b => Continuous.deriv_integral q hq.continuous _ _
  refine ⟨p, contDiff_infty_iff_deriv.mpr ⟨?_, hp ▸ hq⟩, ?_, hp⟩
  · intro b
    exact (hq.continuous.integral_hasStrictDerivAt (-R) b).hasDerivAt.differentiableAt
  · refine HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (Icc (-R) R) from isCompact_Icc) ?_
    intro b hb
    by_contra hout
    apply hb
    change (∫ t in -R..b, q t) = 0
    simp only [mem_Icc, not_and_or, not_le] at hout
    rcases hout with h | h
    · rw [intervalIntegral.integral_symm]
      have hz : ∫ t in b..-R, q t = 0 := by
        rw [intervalIntegral.integral_of_le h.le]
        apply setIntegral_eq_zero_of_ae_eq_zero
        filter_upwards with t ht
        by_contra hq'
        exact (not_lt_of_ge ht.2) (hI (subset_tsupport _ hq')).1
      simp [hz]
    · rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
      exact fun t ht => ⟨(hI (subset_tsupport _ ht)).1, ((hI (subset_tsupport _ ht)).2.trans h).le⟩

private theorem continuous_const_of_weak_deriv_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p → ∫ t, f t * deriv p t = 0) :
    f = fun _ => f 0 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := bump.normed volume
  have hη : ContDiff ℝ ∞ η := bump.contDiff_normed
  have hcη : HasCompactSupport η := bump.hasCompactSupport_normed
  have hiη : ∫ t, η t = 1 := bump.integral_normed
  let c : ℝ := ∫ t, η t * f t
  suffices heq : f = fun _ => c by
    conv_rhs => rw [show f 0 = c from congrFun heq 0]
    exact heq
  apply Measure.eq_of_ae_eq (μ := volume) _ hf continuous_const
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable
    (continuous_const : Continuous (fun _ : ℝ => c)).locallyIntegrable
  intro q hq hcq
  let m := ∫ t, q t
  have hs : HasCompactSupport (fun t => m * η t) := hcη.mul_left
  have hq0 : ∫ t, (q t - m * η t) = 0 := by
    have hmη : Integrable (fun t => m * η t) :=
      (continuous_const.mul hη.continuous).integrable_of_hasCompactSupport hs
    rw [integral_sub (hq.continuous.integrable_of_hasCompactSupport hcq) hmη,
      integral_const_mul, hiη, mul_one, sub_self]
  obtain ⟨p, hp, hcp, hd⟩ := exists_smooth_test_primitive
    (hq.sub (contDiff_const.mul hη)) (hcq.sub hs) hq0
  have hprod : ∫ t, q t * f t - m * (η t * f t) = 0 := by
    have he := h p hp hcp
    rw [hd] at he
    convert he using 1
    congr 1
    funext t
    ring
  have hqf : Integrable (fun t => q t * f t) :=
    (hq.continuous.mul hf).integrable_of_hasCompactSupport hcq.mul_right
  have hmηf : Integrable (fun t => m * (η t * f t)) :=
    (continuous_const.mul (hη.continuous.mul hf)).integrable_of_hasCompactSupport
      hcη.mul_right.mul_left
  rw [integral_sub hqf hmηf, integral_const_mul, sub_eq_zero] at hprod
  simp only [smul_eq_mul, integral_mul_const]
  exact hprod

/-- Integration by parts against a compactly supported test on a line. -/
theorem integral_mul_deriv_of_acl {f g : ℝ → ℝ} {q : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, HasDerivAt f (g t) t)
    (hq : ContDiff ℝ ∞ q) (hcq : HasCompactSupport q) :
    (∫ t, f t * deriv q t) = -(∫ t, g t * q t) := by
  obtain ⟨R, hR, hsub⟩ := hcq.isBounded.subset_ball_lt 0 (0 : ℝ)
  have hI : tsupport q ⊆ Ioo (-R) R := by
    simpa [Real.ball_eq_Ioo] using hsub
  have hqL : q (-R) = 0 := by
    by_contra hn
    exact (lt_irrefl _) (hI (subset_tsupport _ hn)).1
  have hqR : q R = 0 := by
    by_contra hn
    exact (lt_irrefl _) (hI (subset_tsupport _ hn)).2
  have restrict {k : ℝ → ℝ} (hk : support k ⊆ tsupport q) :
      (∫ t in -R..R, k t) = ∫ t, k t :=
    intervalIntegral.integral_eq_integral_of_support_subset
      (hk.trans (hI.trans Ioo_subset_Ioc_self))
  rw [← restrict ((support_mul_subset_right f (deriv q)).trans support_deriv_subset),
    ← restrict ((support_mul_subset_right g q).trans (subset_tsupport q))]
  have hIBP := (hf (-R) R).integral_mul_deriv_eq_deriv_mul
    ((hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval)
  rw [hqL, hqR, mul_zero, mul_zero, sub_self, zero_sub] at hIBP
  rw [hIBP]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with t ht _
  rw [ht.deriv]

/-- A continuous function with a locally integrable weak line derivative equals
the primitive of that derivative, with its original value at the origin. -/
theorem eq_primitive_of_weak_deriv {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : LocallyIntegrable g volume)
    (h : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ t, f t * deriv q t) = -(∫ t, g t * q t)) :
    ∀ b, f b = f 0 + ∫ t in 0..b, g t := by
  let p : ℝ → ℝ := fun b => ∫ t in 0..b, g t
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr ((hg.integrableOn_isCompact
        isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hp : Continuous p := intervalIntegral.continuous_primitive hgi 0
  have hac : ∀ a b, AbsolutelyContinuousOnInterval p a b := by
    intro a b
    let A := min (min a b) 0
    let B := max (max a b) 0
    have hAB : A ≤ B := by dsimp [A, B]; exact (min_le_right _ _).trans (le_max_right _ _)
    have h0 : (0 : ℝ) ∈ uIcc A B := by rw [uIcc_of_le hAB]; exact ⟨min_le_right _ _,
        le_max_right _ _⟩
    apply ((hgi A B).absolutelyContinuousOnInterval_intervalIntegral h0).mono
    rw [uIcc_of_le hAB]
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  have hdiff : ∀ᵐ t, HasDerivAt p (g t) t :=
    (LocallyIntegrable.ae_hasDerivAt_integral hg).mono (fun _ h => h 0)
  have hzero := continuous_const_of_weak_deriv_zero (hf.sub hp) (fun q hq hcq => by
    simp only [Pi.sub_apply, sub_mul]
    have hfd : Integrable (fun t => f t * deriv q t) :=
      (hf.mul (hq.continuous_deriv (by simp))).integrable_of_hasCompactSupport hcq.deriv.mul_left
    have hpd : Integrable (fun t => p t * deriv q t) :=
      (hp.mul (hq.continuous_deriv (by simp))).integrable_of_hasCompactSupport hcq.deriv.mul_left
    rw [integral_sub hfd hpd, h q hq hcq, integral_mul_deriv_of_acl hac hdiff hq hcq, sub_self])
  intro b
  have he := congrFun hzero b
  change f b - p b = f 0 - p 0 at he
  have h0 : p 0 = 0 := by simp [p]
  rw [h0, sub_zero] at he
  simpa [p, add_comm] using sub_eq_iff_eq_add.mp he

end C187

end
