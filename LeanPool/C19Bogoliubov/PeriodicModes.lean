/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.DensityModes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Periodic refinements and operational phase pitch -/

@[expose] public section
namespace C19Bogoliubov

open Complex LeanDirac C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Phase advance of the fundamental axis wave between neighboring sites. -/
def pitch (n : ℕ) : ℝ := axisAngle (n+3)

/-- The native C19 stencil evaluation of the measured pitch. -/
def periodicSymbol (n : ℕ) : ℝ := axisStencilRate (pitch n)/2

theorem pitch_pos (n : ℕ) : 0 < pitch n := by
  unfold pitch axisAngle
  positivity [Real.pi_pos]

theorem pitch_lt_two_pi (n : ℕ) : pitch n < 2*Real.pi := by
  unfold pitch axisAngle
  have hx : (1:ℝ) < (n+3:ℕ) := by exact_mod_cast (by omega : 1 < n+3)
  exact div_lt_self (by positivity [Real.pi_pos]) hx

theorem pitch_tendsto_zero : Tendsto pitch atTop (𝓝 0) := by
  unfold pitch axisAngle
  exact (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi)).comp (tendsto_add_atTop_nat 3)

theorem axis_phase_symbol (x : ℝ) :
    axisStencilRate x/2 = x^2*(6*Real.sinc (x/2)^2) := by
  by_cases h : x=0
  · simp [h,axisStencilRate]
  have hh : x/2 ≠ 0 := div_ne_zero h (by norm_num)
  have hcos : 1-Real.cos x = 2*Real.sin (x/2)^2 := by
    have he := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at he
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  rw [axisStencilRate,hcos,Real.sinc_of_ne_zero hh]
  field_simp [h]
  ring

theorem periodic_symbol_identity (n : ℕ) :
    periodicSymbol n = pitch n^2*(6*Real.sinc (pitch n/2)^2) :=
  axis_phase_symbol _

theorem periodic_symbol_positive (n : ℕ) : 0 < periodicSymbol n := by
  rw [periodic_symbol_identity]
  have hx := pitch_pos n
  have hπ := pitch_lt_two_pi n
  have hsin : 0 < Real.sinc (pitch n/2) := Real.sinc_pos (by
    rw [abs_of_pos (by positivity)]
    linarith)
  positivity

theorem periodic_symbol_tendsto_zero : Tendsto periodicSymbol atTop (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ => axisStencilRate x/2) 0 := by
    unfold axisStencilRate
    fun_prop
  have he := h.tendsto.comp pitch_tendsto_zero
  change Tendsto periodicSymbol atTop (𝓝 (axisStencilRate 0 / 2)) at he
  simpa only [axisStencilRate, Real.cos_zero, sub_self, mul_zero, zero_div] using he

theorem periodic_small_symbol : ∀ᶠ n in atTop, periodicSymbol n ∈ Ioo (0:ℝ) (1/8) := by
  filter_upwards [periodic_symbol_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with n hn
  exact ⟨periodic_symbol_positive n, hn⟩

theorem periodic_spatial_mode (n : ℕ) :
    SpatialMode (periodicC19Geometry (n+3)) (periodicSymbol n) (axisRipple (n+3) 1) := by
  simpa [periodicSymbol,pitch] using axis_ripple_mode (n+3) 1

theorem periodic_nonconstant (n : ℕ) :
    ∃ i : PeriodicCubicSite (n+3), axisRipple (n+3) 1 i ≠ axisRipple (n+3) 1 0 :=
  nonconstant_mode (periodic_spatial_mode n) (periodic_symbol_positive n).ne'
    0 (axis_ripple_origin (n+3) 1)

theorem persistent_periodic_pair {slow fast eps : ℝ}
    (hs : IsolatedSlope (64 / 1000) (65 / 1000) slow)
    (hf : IsolatedSlope (2486 / 1000) (2487 / 1000) fast) (he : 0 < eps) :
    ∀ᶠ n in atTop, ∃ (s t : ℝ) (u v : ℕ → Components ℝ),
      s ∈ slowBand ∧ t ∈ fastBand ∧ |s-slow| < eps ∧ |t-fast| < eps ∧
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n) s u ∧
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n) t v ∧
      (tone (periodicSymbol n) t).re < (tone (periodicSymbol n) s).re := by
  filter_upwards [periodic_symbol_tendsto_zero.eventually (persistent_root hs he),
    periodic_symbol_tendsto_zero.eventually (persistent_root hf he),periodic_small_symbol]
    with n hslow hfast hsym
  obtain ⟨s,hs₀,hs₁,hs₂⟩ := hslow
  obtain ⟨t,ht₀,ht₁,ht₂⟩ := hfast
  have horder : s<t := by linarith [hs₀.2, ht₀.1]
  have hmode := periodic_spatial_mode n
  have horigin := axis_ripple_origin (n+3) 1
  obtain ⟨u,hu⟩ := exact_sound hmode horigin hsym (Or.inl hs₀) hs₂
  obtain ⟨v,hv⟩ := exact_sound hmode horigin hsym (Or.inr ht₀) ht₂
  exact ⟨s,t,u,v,hs₀,ht₀,hs₁,ht₁,hu,hv,tones_separate hsym.1 horder⟩

end
end C19Bogoliubov
