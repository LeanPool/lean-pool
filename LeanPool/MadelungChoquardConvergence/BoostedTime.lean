/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedLattice

/-! # Temporal Taylor quotients of the moving samples -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- A bound on the second derivative throughout one centered time interval
controls both one-sided first-order Taylor errors. -/
theorem time_taylor_one (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (t s M : ℝ)
    (hs : 0 ≤ s) (hM : ∀ y ∈ Icc (t - s) (t + s), ‖iteratedDeriv 2 f y‖ ≤ M)
    (y : ℝ) (hy : y ∈ Icc (t - s) (t + s)) :
    ‖f y - f t - (y - t) • deriv f t‖ ≤ M * s ^ 2 := by
  have hc := convex_Icc (𝕜 := ℝ) (t - s) (t + s)
  have ht : t ∈ Icc (t - s) (t + s) := ⟨by linarith, by linarith⟩
  have hd : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hLip {a b : ℝ} (ha : a ∈ Icc (t - s) (t + s)) (hb : b ∈ Icc (t - s) (t + s)) :
      ‖deriv f a - deriv f b‖ ≤ M * ‖a - b‖ :=
    hc.norm_image_sub_le_of_norm_deriv_le (fun q _ => hd q)
      (fun q hq => by
        simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hM q hq) hb ha
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
  have hAbs (q : ℝ) (hq : q ∈ Icc (t - s) (t + s)) : ‖q - t‖ ≤ s := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  let g (q : ℝ) := f q - (q - t) • deriv f t
  have hder (q : ℝ) : HasDerivAt g (deriv f q - deriv f t) q := by
    have hq := ((hasDerivAt_id q).sub_const t).smul_const (deriv f t)
    have hfq := (hf.differentiable (by norm_num) q).hasDerivAt
    have hdq := hfq.sub hq
    change HasDerivAt g (deriv f q - (1 : ℝ) • deriv f t) q at hdq
    simpa only [one_smul] using hdq
  have hb := hc.norm_image_sub_le_of_norm_deriv_le (fun q _ => (hder q).differentiableAt)
    (fun q hq => by
      rw [(hder q).deriv]
      exact (hLip hq ht).trans (mul_le_mul_of_nonneg_left (hAbs q hq) hMn)) ht hy
  simpa only [g, sub_self, zero_smul, sub_zero, sub_right_comm (f y), pow_two, mul_assoc] using
    hb.trans (mul_le_mul_of_nonneg_left (hAbs y hy) (mul_nonneg hMn hs))

theorem boostedMatter_time_smooth (A : MacroPoint → ℝ) (ha : ContDiff ℝ 2 A)
    (freq k : ℝ) (x : MacroPoint) : ContDiff ℝ 2 (fun t => boostedMatter A freq k t x) := by
  have hangle : ContDiff ℝ 2 (fun t => boostAngle freq k t x) := by unfold boostAngle; fun_prop
  have htrans : ContDiff ℝ 2 (fun t : ℝ => x - t • boostVelocity k) := by fun_prop
  exact ((ofRealCLM.contDiff.comp hangle).mul contDiff_const).cexp.mul
    (ofRealCLM.contDiff.comp (ha.comp htrans))

theorem boostedPotential_time_smooth (V : MacroPoint → ℝ) (hv : ContDiff ℝ 2 V)
    (k : ℝ) (x : MacroPoint) :
    ContDiff ℝ 2 (fun t => (boostedPotential V k t x : ℂ)) := by
  have htrans : ContDiff ℝ 2 (fun t : ℝ => x - t • boostVelocity k) := by fun_prop
  exact ofRealCLM.contDiff.comp (hv.comp htrans)

/-- Bounds for the temporal quantities in both native defects. The χ bound
uses the cancellation of the first derivative in the centered difference. -/
theorem moving_time_quotients {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ s : ℝ) (x : MacroPoint)
    (hs : 0 < s) {Mψ Mχ : ℝ}
    (hψ : ∀ r ∈ Icc (τ - s) (τ + s),
      ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t x) r‖ ≤ Mψ)
    (hχ : ∀ r ∈ Icc (τ - s) (τ + s),
      ‖iteratedDeriv 2 (fun t => (boostedPotential V k t x : ℂ)) r‖ ≤ Mχ) :
    let p := fun t => boostedMatter A freq k t x
    let v := fun t => (boostedPotential V k t x : ℂ)
    let B := boostedTimeRate A freq k τ x
    ‖(p (τ - s) - p τ + (s : ℂ) * B) / (s : ℂ) ^ 2‖ ≤ Mψ ∧
    ‖(p (τ + s) - p τ - (s : ℂ) * B) / (s : ℂ) ^ 2‖ ≤ Mψ ∧
    ‖(v (τ + s) - 2 * v τ + v (τ - s)) / (s : ℂ) ^ 2‖ ≤ 2 * Mχ := by
  intro p v B
  have hp := boostedMatter_time_smooth A (profile.matterSmooth.of_le (by norm_num)) freq k x
  have hv := boostedPotential_time_smooth V (profile.regulatorSmooth.of_le (by norm_num)) k x
  have hb : deriv p τ = B := (boostedMatter_time_derivative A
    (profile.matterSmooth.differentiable (by norm_num)) freq k τ x).deriv
  have hL : τ - s ∈ Icc (τ - s) (τ + s) := left_mem_Icc.mpr (by linarith)
  have hR : τ + s ∈ Icc (τ - s) (τ + s) := right_mem_Icc.mpr (by linarith)
  have hΔL : τ - s - τ = -s := by ring
  have hΔR : τ + s - τ = s := by ring
  have hn : ‖(s : ℂ) ^ 2‖ = s ^ 2 := by simp [norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs]
  have hnpos : 0 < s ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, hn, div_le_iff₀ hnpos]
    have h := time_taylor_one p hp τ s Mψ hs.le hψ (τ - s) hL
    rw [hb, hΔL, neg_smul, sub_neg_eq_add] at h
    exact h
  · rw [norm_div, hn, div_le_iff₀ hnpos]
    have h := time_taylor_one p hp τ s Mψ hs.le hψ (τ + s) hR
    rwa [hb, hΔR] at h
  · rw [norm_div, hn, div_le_iff₀ hnpos]
    have h₁ := time_taylor_one v hv τ s Mχ hs.le hχ (τ + s) hR
    have h₂ := time_taylor_one v hv τ s Mχ hs.le hχ (τ - s) hL
    rw [hΔL] at h₂
    rw [hΔR] at h₁
    rw [show v (τ + s) - 2 * v τ + v (τ - s) =
      (v (τ + s) - v τ - s • deriv v τ) + (v (τ - s) - v τ - (-s) • deriv v τ) by
        rw [neg_smul]; ring]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem moving_time_quotient_coefficients {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ s : ℝ) (x : MacroPoint) :
    ∃ Mψ Mχ : ℝ, 0 ≤ Mψ ∧ 0 ≤ Mχ ∧
      (∀ r ∈ Icc (τ - s) (τ + s), ‖iteratedDeriv 2 (fun t => boostedMatter A freq k t x) r‖ ≤ Mψ) ∧
      (∀ r ∈ Icc (τ - s) (τ + s), ‖iteratedDeriv 2 (fun t => (boostedPotential V k t x : ℂ)) r‖ ≤
        Mχ) :=
        by
  have hc := isCompact_Icc (a := τ - s) (b := τ + s)
  have hp := boostedMatter_time_smooth A (profile.matterSmooth.of_le (by norm_num)) freq k x
  have hv := boostedPotential_time_smooth V (profile.regulatorSmooth.of_le (by norm_num)) k x
  obtain ⟨m, hm⟩ := hc.exists_bound_of_continuousOn (hp.continuous_iteratedDeriv' 2).continuousOn
  obtain ⟨n, hn⟩ := hc.exists_bound_of_continuousOn (hv.continuous_iteratedDeriv' 2).continuousOn
  exact ⟨max m 0, max n 0, le_max_right _ _, le_max_right _ _,
    fun r hr => (hm r hr).trans (le_max_left _ _), fun r hr => (hn r hr).trans (le_max_left _ _)⟩

end
end C19Madelung
