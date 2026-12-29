/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Threshold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The resolved axis has the cold wave Jeans dispersion -/
@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Resolved native pitch on the weak-occupation scale.
The uniform rotating matter wave provides the time reference. -/
def resolvedPitch (s ξ : ℝ) : ℝ := Real.sqrt (coldAmplitude s)*ξ

/-- Removable extension of the native axis symbol divided by the matter amplitude. -/
def resolvedSymbol (s ξ : ℝ) : ℝ := 6*ξ^2*Real.sinc (resolvedPitch s ξ/2)^2

theorem resolved_symbol_identity {s ξ : ℝ} (hs : 0 < s) :
    axisStencilRate (resolvedPitch s ξ)/2 = coldAmplitude s*resolvedSymbol s ξ := by
  by_cases hx : ξ = 0
  · simp [hx, resolvedPitch, resolvedSymbol, axisStencilRate]
  have hp : 0 < coldAmplitude s := by unfold coldAmplitude; positivity [coldScale_pos]
  have ht : resolvedPitch s ξ/2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hp).ne' hx) (by norm_num)
  have hsq : (resolvedPitch s ξ/2)^2 = coldAmplitude s*ξ^2/4 := by
    unfold resolvedPitch
    calc
      _ = Real.sqrt (coldAmplitude s)^2*ξ^2/4 := by ring
      _ = _ := by rw [Real.sq_sqrt hp.le]
  rw [resolvedSymbol, Real.sinc_of_ne_zero ht, div_pow, hsq]
  have hcos : 1-Real.cos (resolvedPitch s ξ) = 2*Real.sin (resolvedPitch s ξ/2)^2 := by
    have he := Real.cos_two_mul (resolvedPitch s ξ/2)
    rw [show 2*(resolvedPitch s ξ/2) = resolvedPitch s ξ by ring] at he
    nlinarith [Real.sin_sq_add_cos_sq (resolvedPitch s ξ/2)]
  rw [axisStencilRate, hcos]
  field_simp [hp.ne', hx]
  ring

theorem resolved_symbol_continuous (ξ : ℝ) : Continuous (fun s => resolvedSymbol s ξ) := by
  unfold resolvedSymbol resolvedPitch coldAmplitude
  have h : Continuous (fun s : ℝ => Real.sqrt (coldScale*s^5)*ξ/2) := by fun_prop
  exact continuous_const.mul ((Real.continuous_sinc.comp h).pow 2)

@[simp] theorem resolved_symbol_at_zero (ξ : ℝ) : resolvedSymbol 0 ξ = 6*ξ^2 := by
  simp [resolvedSymbol, resolvedPitch, coldAmplitude]

theorem realized_symbol_limit (ξ : ℝ) :
    Tendsto (fun s => axisStencilRate (resolvedPitch s ξ)/(2*coldAmplitude s))
      (𝓝[>] (0:ℝ)) (𝓝 (6*ξ^2)) := by
  have h : Tendsto (fun s => resolvedSymbol s ξ) (𝓝 (0:ℝ)) (𝓝 (6*ξ^2)) := by
    rw [← resolved_symbol_at_zero]
    exact (resolved_symbol_continuous ξ).continuousAt
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with s hs
  change 0 < s at hs
  have hp : 0 < coldAmplitude s := by unfold coldAmplitude; positivity [coldScale_pos]
  have h := resolved_symbol_identity (ξ := ξ) hs
  field_simp [hp.ne'] at h ⊢
  linarith

/-- The slow-time spectral parameter, with negative sign relative to frequency squared. -/
def jeansParameter (ξ : ℝ) : ℝ := (4*(361-(6*ξ^2)^2))/1083

theorem standard_wave_form (ξ : ℝ) :
    -jeansParameter ξ = (48/361)*ξ^4-4/3 := by
  unfold jeansParameter
  ring

/-- The cold branch changes sign at the axis wave number selected by the native coefficients. -/
theorem cold_wave_cutoff (ξ : ℝ) :
    0 < jeansParameter ξ ↔ |ξ| < Real.sqrt (19/6) := by
  have h₀ : 0 ≤ (6:ℝ)*ξ^2 := by positivity
  have h₁ : Real.sqrt (19/6:ℝ)^2 = 19/6 := Real.sq_sqrt (by norm_num)
  have h₂ : 0 < Real.sqrt (19/6:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold jeansParameter
  constructor
  · intro h
    by_contra! hbad
    have hsq := mul_self_le_mul_self h₂.le hbad
    have hk : 19 ≤ 6*ξ^2 := by nlinarith [sq_abs ξ]
    have hk' := mul_self_le_mul_self (show (0:ℝ) ≤ 19 by norm_num) hk
    nlinarith
  · intro h
    have hsq := mul_self_lt_mul_self (abs_nonneg ξ) h
    have hk : 6*ξ^2 < 19 := by nlinarith [sq_abs ξ]
    have hk' := mul_self_lt_mul_self h₀ hk
    nlinarith

/-- A slow clock frequency expressed as a centered temporal symbol. -/
def slowTemporalSymbol (s ω : ℝ) : ℝ :=
  -ω^2 * Real.sinc (timeStep*coldAmplitude s*ω/2)^2

theorem slow_temporal_symbol_exact (s ω : ℝ) :
    coldAmplitude s^2*slowTemporalSymbol s ω =
      2*(Real.cos (timeStep*coldAmplitude s*ω)-1)/timeStep^2 := by
  let p := coldAmplitude s
  let a := timeStep*p*ω/2
  have ht : timeStep ≠ 0 := by norm_num [timeStep]
  have hcos : Real.cos (timeStep*p*ω)-1 = -2*Real.sin a^2 := by
    have he := Real.cos_two_mul a
    rw [show 2*a = timeStep*p*ω by unfold a; ring] at he
    nlinarith [Real.sin_sq_add_cos_sq a]
  change p^2*(-ω^2*Real.sinc a^2) = _
  rw [hcos]
  by_cases ha : a = 0
  · rw [ha, Real.sin_zero, Real.sinc_zero]
    have hz : p*ω=0 := by
      have he := (div_eq_zero_iff.mp ha).resolve_right (by norm_num)
      exact (mul_eq_zero.mp (show timeStep*(p*ω)=0 by
        unfold a at ha
        rw [← mul_assoc]
        exact he)).resolve_left ht
    linear_combination -(p*ω)*hz
  · rw [Real.sinc_of_ne_zero ha]
    field_simp [ht, ha]
    unfold a
    ring

theorem slow_temporal_symbol_continuous (ω : ℝ) : Continuous (fun s => slowTemporalSymbol s ω) := by
  unfold slowTemporalSymbol coldAmplitude
  have h : Continuous (fun s : ℝ => timeStep*(coldScale*s^5)*ω/2) := by fun_prop
  exact continuous_const.mul ((Real.continuous_sinc.comp h).pow 2)

@[simp] theorem slow_temporal_symbol_at_zero (ω : ℝ) : slowTemporalSymbol 0 ω = -ω^2 := by
  simp [slowTemporalSymbol, coldAmplitude]

theorem slow_temporal_symbol_limit (ω : ℝ) :
    Tendsto (fun s => slowTemporalSymbol s ω) (𝓝 (0:ℝ)) (𝓝 (-ω^2)) := by
  rw [← slow_temporal_symbol_at_zero]
  exact (slow_temporal_symbol_continuous ω).continuousAt

theorem coupled_resolved_continuous (ξ d : ℝ) :
    Continuous (fun s => coldDeterminant s (resolvedSymbol s ξ) d) := by
  have h := resolved_symbol_continuous ξ
  unfold coldDeterminant scaledRadialMinor scaledPhaseMinor scaledRadial scaledPhase
    carrierCos carrierSinSq centeredPhaseRateSq restRate occupation calibrationWell
    coldDensity coldAmplitude
  fun_prop

theorem coupled_resolved_limit (ξ d : ℝ) :
    Tendsto (fun s => coldDeterminant s (resolvedSymbol s ξ) d) (𝓝 0)
      (𝓝 (4*(6*ξ^2)^2*(1083*(d-jeansParameter ξ)))) := by
  have h := (coupled_resolved_continuous ξ d).continuousAt (x := 0)
  change Tendsto (fun s => coldDeterminant s (resolvedSymbol s ξ) d) (𝓝 0)
    (𝓝 (coldDeterminant 0 (resolvedSymbol 0 ξ) d)) at h
  rw [show coldDeterminant 0 (resolvedSymbol 0 ξ) d =
      4*(6*ξ^2)^2*(1083*(d-jeansParameter ξ)) by
    rw [resolved_symbol_at_zero, cold_determinant_zero]
    unfold jeansParameter
    ring] at h
  exact h

theorem cold_det_continuous_time (s k : ℝ) : Continuous (coldDeterminant s k) := by
  unfold coldDeterminant scaledRadialMinor scaledPhaseMinor scaledRadial scaledPhase
  fun_prop

/-- Nearby exact centered roots exist on the weakly occupied lattice. This uses
signs on both sides of the limiting root rather than assuming root convergence
from pointwise convergence of the determinant. -/
theorem resolved_roots_close {ξ ε : ℝ} (hξ : ξ ≠ 0) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ d ∈ Ioo (jeansParameter ξ-ε) (jeansParameter ξ+ε),
      determinant (coldDensity s) (axisStencilRate (resolvedPitch s ξ)/2)
        (coldAmplitude s^2*d) = 0 := by
  let l := jeansParameter ξ-ε
  let r := jeansParameter ξ+ε
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have hl : 4*(6*ξ^2)^2*(1083*(l-jeansParameter ξ)) < 0 := by
    have h₁ : 0 < (4:ℝ)*(6*ξ^2)^2 := by positivity
    exact mul_neg_of_pos_of_neg h₁ (by dsimp [l]; linarith)
  have hr : 0 < 4*(6*ξ^2)^2*(1083*(r-jeansParameter ξ)) := by
    have h₁ : 0 < (4:ℝ)*(6*ξ^2)^2 := by positivity
    exact mul_pos h₁ (by dsimp [r]; linarith)
  have hl' : ∀ᶠ s in 𝓝[>] (0:ℝ), coldDeterminant s (resolvedSymbol s ξ) l < 0 :=
    ((coupled_resolved_limit ξ l).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hl)
  have hr' : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < coldDeterminant s (resolvedSymbol s ξ) r :=
    ((coupled_resolved_limit ξ r).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hr)
  filter_upwards [hl', hr', self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with s hs₁ hs₂ hs
  change coldDeterminant s (resolvedSymbol s ξ) l < 0 at hs₁
  change 0 < coldDeterminant s (resolvedSymbol s ξ) r at hs₂
  obtain ⟨d, hd, hz⟩ := intermediate_value_Icc hlr
    (cold_det_continuous_time s (resolvedSymbol s ξ)).continuousOn ⟨hs₁.le, hs₂.le⟩
  refine ⟨d, ⟨lt_of_le_of_ne hd.1 (by rintro rfl; exact hs₁.ne hz),
    lt_of_le_of_ne hd.2 (by rintro rfl; exact hs₂.ne hz.symm)⟩, ?_⟩
  rw [resolved_symbol_identity hs, cold_determinant_identity, hz, mul_zero]

/-- The roots used in the weak-occupation limit stay on admissible native orbits. -/
theorem resolved_occupied_roots_close {ξ ε : ℝ} (hξ : ξ ≠ 0) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Background (coldDensity s) ∧
      ∃ d ∈ Ioo (jeansParameter ξ-ε) (jeansParameter ξ+ε),
        determinant (coldDensity s) (axisStencilRate (resolvedPitch s ξ)/2)
          (coldAmplitude s^2*d) = 0 := by
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < 1 := (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds
  filter_upwards [resolved_roots_close hξ hε, hsmall, self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
    with s hroot hs hpos
  exact ⟨cold_background hpos hs.le, hroot⟩

end
end C19Jeans
