/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.OccupiedOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Independent linearization of the scalar Gross–Pitaevskii model -/

@[expose] public section
namespace C19GrossPitaevskii

open Complex
noncomputable section

/-- Gross–Pitaevskii interaction in the frame rotating with the uniform density. -/
def cubicForce (coupling density : ℝ) (z : ℂ) : ℂ := (coupling * (normSq z - density) : ℝ) * z

/-- A real launch parameter varying the radial and angular components of the envelope. -/
def variation (a x y ε : ℝ) : ℂ := ⟨a + x * ε, y * ε⟩

/-- Change in the actual scalar density along the variation. -/
def densityChange (a x y ε : ℝ) : ℝ :=
  2 * a * x * ε + (x^2 + y^2) * ε^2

theorem density_variation_exact (a x y ε : ℝ) :
    normSq (variation a x y ε) - a^2 = densityChange a x y ε := by
  simp only [variation, normSq_apply, densityChange]
  ring

theorem cubic_real_exact (g a x y ε : ℝ) :
    (cubicForce g (a^2) (variation a x y ε)).re =
      g * (densityChange a x y ε * (a + x * ε)) := by
  unfold cubicForce
  rw [density_variation_exact]
  simp [variation, mul_assoc]

theorem cubic_imag_exact (g a x y ε : ℝ) :
    (cubicForce g (a^2) (variation a x y ε)).im =
      g * (densityChange a x y ε * (y * ε)) := by
  unfold cubicForce
  rw [density_variation_exact]
  simp [variation, mul_assoc]

theorem density_variation_derivative (a x y : ℝ) :
    HasDerivAt (densityChange a x y) (2 * a * x) 0 := by
  unfold densityChange
  have hl := (hasDerivAt_id (0 : ℝ)).const_mul (2 * a * x)
  have hq := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (x^2 + y^2)
  convert hl.add hq using 1
  · rfl
  · norm_num [id_eq]

/-- The radial cubic shift is (2g a^2) and the angular cubic shift vanishes. -/
theorem cubic_force_linearization (g a x y : ℝ) :
    HasDerivAt (fun ε => (cubicForce g (a^2) (variation a x y ε)).re)
      (2 * g * a^2 * x) 0 ∧
    HasDerivAt (fun ε => (cubicForce g (a^2) (variation a x y ε)).im) 0 0 := by
  have hr := ((hasDerivAt_id (0 : ℝ)).const_mul x).const_add a
  have hi := (hasDerivAt_id (0 : ℝ)).const_mul y
  have hd := density_variation_derivative a x y
  constructor
  · simp only [cubic_real_exact]
    convert (hd.mul hr).const_mul g using 1
    · rfl
    · simp [densityChange]
      ring
  · simp only [cubic_imag_exact]
    convert (hd.mul hi).const_mul g using 1
    · rfl
    · simp [densityChange]

/-- Positive-frequency equations for a radial cosine and an angular negative sine. -/
def modeRows (phaseRate radialRate frequency amplitude phase : ℝ) : Prop :=
  frequency * amplitude = phaseRate * phase ∧
    frequency * phase = radialRate * amplitude

/-- Both scalar Laplacians carry the same coefficient. The cubic term adds a radial shift. -/
def cubicMode (α g ρ ξ frequency amplitude phase : ℝ) : Prop :=
  modeRows (α * ξ^2) (α * ξ^2 + 2 * g * ρ) frequency amplitude phase

/-- Squared frequency implied by the standard scalar cubic model. -/
def cubicDispersion (α g ρ ξ : ℝ) : ℝ := (α * ξ^2) * (α * ξ^2 + 2 * g * ρ)

theorem mode_dispersion {p r ω a s : ℝ} (ha : a ≠ 0) (hm : modeRows p r ω a s) :
    ω^2 = p * r := by
  have he : (ω^2 - p * r) * a = 0 := by
    unfold modeRows at hm
    linear_combination ω * hm.1 + p * hm.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ha)

theorem cubic_mode_dispersion {α g ρ ξ ω a s : ℝ} (ha : a ≠ 0) (hm : cubicMode α g ρ ξ ω a s) :
    ω^2 = cubicDispersion α g ρ ξ := mode_dispersion ha hm

theorem mode_from_dispersion {p r ω : ℝ} (hω : ω ^ 2 = p * r) :
    modeRows p r ω p ω := by
  constructor
  · ring
  · simpa only [pow_two, mul_comm r p] using hω

theorem cubic_dispersion_expanded (α g ρ ξ : ℝ) :
    cubicDispersion α g ρ ξ = (2 * α * g * ρ) * ξ^2 + α^2 * ξ^4 := by
  unfold cubicDispersion
  ring

/-- The two coordinate functions realizing an oscillatory Fourier mode. -/
def modeSignal (ω a s t : ℝ) : ℝ × ℝ :=
  (a * Real.cos (ω * t), -s * Real.sin (ω * t))

theorem mode_signal_evolves {p r ω a s : ℝ} (h : modeRows p r ω a s) (t : ℝ) :
    HasDerivAt (fun τ => (modeSignal ω a s τ).1) (p * (modeSignal ω a s t).2) t ∧
    HasDerivAt (fun τ => (modeSignal ω a s τ).2) (-(r * (modeSignal ω a s t).1)) t := by
  have ht := (hasDerivAt_id t).const_mul ω
  have hc := (ht.cos).const_mul a
  have hs := (ht.sin).const_mul (-s)
  have har : a * ω = p * s := by simpa only [mul_comm a ω] using h.1
  have hsr : s * ω = r * a := by simpa only [mul_comm s ω] using h.2
  unfold modeSignal
  constructor
  · convert hc using 1
    · rfl
    · change p * (-s * Real.sin (ω * t)) = a * (-Real.sin (ω * t) * (ω * 1))
      linear_combination Real.sin (ω * t) * har
  · convert hs using 1
    · rfl
    · change -(r * (a * Real.cos (ω * t))) = -s * (Real.cos (ω * t) * (ω * 1))
      linear_combination Real.cos (ω * t) * hsr

theorem cubic_positive_wave {α g ρ ξ : ℝ} (hα : 0 < α) (hg : 0 ≤ g) (hρ : 0 ≤ ρ)
    (hξ : ξ ≠ 0) :
    ∃ ω a s, 0 < ω ∧ 0 < a ∧ ω^2 = cubicDispersion α g ρ ξ ∧
      cubicMode α g ρ ξ ω a s := by
  let p := α * ξ^2
  let r := p + 2 * g * ρ
  have hp : 0 < p := mul_pos hα (sq_pos_of_ne_zero hξ)
  have hr : 0 < r := add_pos_of_pos_of_nonneg hp (by positivity)
  let ω := Real.sqrt (p * r)
  have hω : ω^2 = p * r := Real.sq_sqrt (mul_nonneg hp.le hr.le)
  exact ⟨ω, p, ω, Real.sqrt_pos.mpr (mul_pos hp hr), hp, hω, mode_from_dispersion hω⟩

end
end C19GrossPitaevskii
