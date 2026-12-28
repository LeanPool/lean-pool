/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Radial
public import LeanPool.C19YoungInterference.RetardedTrace
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # A smooth localized outgoing pulse and a nonzero receiver tone -/

@[expose] public section

namespace YoungInterference.ScreenPulse

noncomputable section
open MeasureTheory Radial Screen Filter
open scoped Topology BigOperators

/-- Smooth finite-duration emission centered at the specified negative time. -/
def bump : ContDiffBump (-2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Real pulse profile used for both outgoing launches. -/
def profile (t : ℝ) : ℝ := bump t

theorem profile_smooth : ContDiff ℝ 4 profile := bump.contDiff

theorem profile_support : Function.support profile ⊆ Set.Icc (-5 / 2) (-3 / 2) := by
  intro t ht
  have he : t ∈ Metric.ball (-2 : ℝ) bump.rOut := by
    rw [← bump.support_eq]
    exact ht
  rw [Metric.mem_ball, Real.dist_eq] at he
  change |t - (-2)| < (1 : ℝ) / 2 at he
  exact ⟨by linarith [(abs_lt.mp he).1], by linarith [(abs_lt.mp he).2]⟩

theorem profile_zero_of_high {t : ℝ} (ht : -3 / 2 < t) : profile t = 0 := by
  by_contra hn
  exact (not_le_of_gt ht) (profile_support hn).2

theorem profile_zero_of_low {t : ℝ} (ht : t < -5 / 2) : profile t = 0 := by
  by_contra hn
  exact (not_le_of_gt ht) (profile_support hn).1

theorem outgoing_shell_inner {c t r : ℝ} (hc : 0 < c) (hr : r < c * (t + 3 / 2)) :
    pulse profile c t r = 0 := by
  unfold pulse
  rw [profile_zero_of_high, zero_div]
  linarith [(div_lt_iff₀ hc).mpr (by rwa [mul_comm])]

theorem outgoing_shell_outer {c t r : ℝ} (hc : 0 < c) (hr : c * (t + 5 / 2) < r) :
    pulse profile c t r = 0 := by
  unfold pulse
  rw [profile_zero_of_low, zero_div]
  linarith [(lt_div_iff₀ hc).mpr (by rwa [mul_comm])]

/-- A pulse initially supported away from the center is smooth across the
center on every spatial line throughout the positive-time flight. -/
theorem outgoing_line_smooth {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (x v : Fin 3 → ℝ) :
    ContDiff ℝ 4 (fun a => pulse profile c t (lineRadius x v a)) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hR : lineRadius x v s = 0
  · have hcontinuous : ContinuousAt (lineRadius x v) s := by unfold lineRadius; fun_prop
    have hlim : 0 < c * (t + 3 / 2) := by positivity
    have hclose : ∀ᶠ a : ℝ in 𝓝 s, lineRadius x v a < c * (t + 3 / 2) := by
      have hm : ∀ᶠ y : ℝ in 𝓝 (lineRadius x v s), y < c * (t + 3 / 2) := by
        rw [hR]
        exact gt_mem_nhds hlim
      exact hcontinuous.eventually hm
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hclose] with a ha
    exact outgoing_shell_inner hc ha
  · have hsq : (∑ i, (x i + s * v i) ^ 2) ≠ 0 :=
      fun he => hR (by simp [lineRadius, he])
    have hd : ContDiffAt ℝ 4 (fun a : ℝ => ∑ i, (x i + a * v i) ^ 2) s := by fun_prop
    have hdist : ContDiffAt ℝ 4 (lineRadius x v) s := hd.sqrt hsq
    have hi : ContDiffAt ℝ 4 (fun a => t - lineRadius x v a / c) s :=
      contDiffAt_const.sub (hdist.div contDiffAt_const hc.ne')
    unfold pulse
    exact (profile_smooth.contDiffAt.comp s hi).div hdist hR

/-- Complex embedding of the real emitted pulse profile. -/
def signal (t : ℝ) : ℂ := (profile t : ℂ)

theorem reference_integrable (omega : ℝ) : Integrable (toneIntegrand omega signal) := by
  have hc : Continuous phasor := by
    have he : phasor = fun t => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [phasor, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]
    rw [he]
    fun_prop
  have hsignal : Continuous signal := Complex.continuous_ofReal.comp profile_smooth.continuous
  have hp : Continuous (toneIntegrand omega signal) :=
    (hc.comp (continuous_const.mul continuous_id)).mul hsignal
  have hs : HasCompactSupport signal := by
    have he : Function.support signal = Function.support profile := by
      ext t
      simp [signal, Function.mem_support]
    unfold HasCompactSupport
    rw [tsupport, he]
    exact bump.hasCompactSupport
  exact hp.integrable_of_hasCompactSupport hs.mul_left

theorem nonzero_tone : 0 < (tone (1 / 10) signal).re := by
  have hi := reference_integrable (1 / 10)
  have he (t : ℝ) : (toneIntegrand (1 / 10) signal t).re =
      Real.cos ((1 / 10) * t) * profile t := by
    simp [toneIntegrand, phasor, signal, Complex.mul_re]
  have hp : Continuous (fun t => Real.cos ((1 / 10) * t) * profile t) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul profile_smooth.continuous
  have hpos (t : ℝ) : 0 ≤ Real.cos ((1 / 10) * t) * profile t := by
    by_cases ht : profile t = 0
    · simp [ht]
    · have hr := profile_support ht
      have hh : (1 / 10 : ℝ) * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_gt_three, hr.1], by linarith [Real.pi_gt_three, hr.2]⟩
      exact mul_nonneg (Real.cos_pos_of_mem_Ioo hh).le bump.nonneg
  have hb : profile (-2) = 1 := by
    exact bump.one_of_mem_closedBall (by simp [bump])
  have hn : Real.cos ((1 / 10) * (-2)) * profile (-2) ≠ 0 := by
    rw [hb,mul_one]
    have hr : (1 / 10 : ℝ) * (-2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    exact (Real.cos_pos_of_mem_Ioo hr).ne'
  change 0 < RCLike.re (∫ t, toneIntegrand (1 / 10) signal t)
  rw [← integral_re hi]
  change 0 < ∫ t, (toneIntegrand (1 / 10) signal t).re
  simp_rw [he]
  have hi' := hi.re
  change Integrable (fun t => (toneIntegrand (1 / 10) signal t).re) at hi'
  simp_rw [he] at hi'
  exact integral_pos_of_integrable_nonneg_ne_zero hp hi' hpos hn

theorem reaches_receiver (speed r : ℝ) (hr : r ≠ 0) :
    tone (1 / 10) (outgoingTrace speed r signal) ≠ 0 := by
  rw [outgoingTone]
  have h := normSq_phasor ((1 / 10) * (r / speed))
  have hphas : phasor ((1 / 10) * (r / speed)) ≠ 0 := by
    intro he
    rw [he, map_zero] at h
    norm_num at h
  have hs : tone (1 / 10) signal ≠ 0 := by
    intro he
    have hp := nonzero_tone
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast inv_ne_zero hr) hphas) hs


theorem one_trace_support (speed r : ℝ) :
    Function.support (outgoingTrace speed r signal) ⊆
      Set.Icc (r / speed - 5 / 2) (r / speed - 3 / 2) := by
  intro t ht
  have hp : profile (t - r / speed) ≠ 0 := by
    intro hz
    exact ht (by simp [outgoingTrace, signal, hz])
  have hi := profile_support hp
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- A detector window that covers both actual arrivals captures the whole
tone. The hypothesis is about travel times and pulse duration only. -/
theorem complete_window (omega speed r₀ r₁ sign T : ℝ)
    (h₀ : 0 < r₀ / speed - 5 / 2) (h₁ : 0 < r₁ / speed - 5 / 2)
    (hT₀ : r₀ / speed - 3 / 2 ≤ T) (hT₁ : r₁ / speed - 3 / 2 ≤ T) :
    Function.support (toneIntegrand omega (pairTrace speed r₀ r₁ sign signal)) ⊆
      Set.Ioc 0 T := by
  intro t ht
  by_cases hx : outgoingTrace speed r₀ signal t = 0
  · have hy : outgoingTrace speed r₁ signal t ≠ 0 := by
      intro hz
      exact ht (by simp [toneIntegrand, pairTrace, hx, hz])
    have he := one_trace_support speed r₁ hy
    exact ⟨h₁.trans_le he.1, he.2.trans hT₁⟩
  · have he := one_trace_support speed r₀ hx
    exact ⟨h₀.trans_le he.1, he.2.trans hT₀⟩

/-- Smoothness and finite duration of the actual emitted pulse supply the
detector's time-quadrature regularity. -/
theorem continuous_lipschitz_trace (speed r₀ r₁ sign : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ Continuous (pairTrace speed r₀ r₁ sign signal) ∧
      ∀ t u, ‖pairTrace speed r₀ r₁ sign signal t - pairTrace speed r₀ r₁ sign signal u‖ ≤ D *
        |t - u| := by
  let f := pairTrace speed r₀ r₁ sign signal
  have hs (t : ℝ) : ContDiff ℝ 4 (fun s : ℝ => signal (s - t)) := by
    unfold signal
    exact Complex.ofRealCLM.contDiff.comp (profile_smooth.comp (by fun_prop))
  have ho (r : ℝ) : ContDiff ℝ 4 (outgoingTrace speed r signal) := by
    unfold outgoingTrace
    exact contDiff_const.mul (hs (r / speed))
  have hf : ContDiff ℝ 4 f := (ho r₀).add (contDiff_const.mul (ho r₁))
  let A := Set.Icc (r₀ / speed - 5 / 2) (r₀ / speed - 3 / 2)
  let B := Set.Icc (r₁ / speed - 5 / 2) (r₁ / speed - 3 / 2)
  have hcompact : IsCompact (A ∪ B) := isCompact_Icc.union isCompact_Icc
  have hclosed : IsClosed (A ∪ B) := isClosed_Icc.union isClosed_Icc
  have hc : HasCompactSupport f := by
    apply hcompact.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hclosed
    intro t ht
    by_cases h : outgoingTrace speed r₀ signal t = 0
    · right
      apply one_trace_support speed r₁
      intro he
      exact ht (by simp [f, pairTrace, h, he])
    · exact Or.inl (one_trace_support speed r₀ h)
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by decide)
  refine ⟨D, D.coe_nonneg, hf.continuous, fun t u => ?_⟩
  simpa only [dist_eq_norm, Real.norm_eq_abs] using hD.dist_le_mul t u

end
end YoungInterference.ScreenPulse
