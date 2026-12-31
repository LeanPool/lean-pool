/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.StandingMadelung

/-! # An exact moving continuum reference for the lattice proof -/

@[expose] public section

namespace C19Madelung

open C19Core.CoarseGraining C19SchrodingerPoisson
noncomputable section

/-- Continuum profile displaced at constant velocity in slow time. -/
def translatedProfile (f : MacroPoint → ℝ) (v : MacroPoint) (τ : ℝ)
    (x : MacroPoint) : ℝ := f (x - τ • v)

private theorem translated_fderiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : MacroPoint → Y) (hf : Differentiable ℝ f) (y x : MacroPoint) :
    fderiv ℝ (fun g => f (g - y)) x = fderiv ℝ f (x - y) := by
  have h := (hf (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using h.fderiv

theorem continuumLap_translated (f : MacroPoint → ℝ) (hf : ContDiff ℝ 4 f)
    (v : MacroPoint) (τ : ℝ) (x : MacroPoint) :
    continuumLap (translatedProfile f v τ) x = continuumLap f (x - τ • v) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgrad : fderiv ℝ (translatedProfile f v τ) =
      fun g => fderiv ℝ f (g - τ • v) := funext fun g => translated_fderiv f h1 (τ • v) g
  unfold continuumLap trace macroHessian
  rw [hgrad, translated_fderiv (fderiv ℝ f) h2 (τ • v) x]

/-- Ordinary continuity for a density advected at a constant nonzero velocity.
The spatial derivative is that of the translated density itself. -/
theorem translating_density_continuity (ρ : MacroPoint → ℝ) (hρ : Differentiable ℝ ρ)
    (v x : MacroPoint) (τ : ℝ) :
    HasDerivAt (fun t => translatedProfile ρ v t x)
      (-(fderiv ℝ (translatedProfile ρ v τ) x v)) τ := by
  have hline : HasDerivAt (fun t : ℝ => x - t • v) (-v) τ := by
    have h := (hasDerivAt_const τ x).sub ((hasDerivAt_id τ).smul_const v)
    change HasDerivAt (fun t : ℝ => x - t • v) (0 - 1 • v) τ at h
    simpa only [one_smul, zero_sub] using h
  rw [show fderiv ℝ (translatedProfile ρ v τ) x = fderiv ℝ ρ (x - τ • v) from
    translated_fderiv ρ hρ (τ • v) x]
  have h := (hρ (x - τ • v)).hasFDerivAt.comp_hasDerivAt τ hline
  change HasDerivAt (fun t => ρ (x - t • v)) (fderiv ℝ ρ (x - τ • v) (-v)) τ at h
  simpa only [translatedProfile, map_neg] using h

/-- The translated matter and regulator profiles obey the same Poisson and
Bohm-potential balance as the verified rest profile. This is an exact
continuum reference, independent of any proposed lattice launch. -/
theorem moving_madelung_reference {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (v x : MacroPoint) (τ : ℝ) :
    let a := translatedProfile A v τ
    let b := translatedProfile V v τ
    12 * continuumLap b x = 19 * (a x) ^ 2 ∧
      (a x ≠ 0 → b x + standingBohm a x = freq) ∧
      HasDerivAt (fun t => (translatedProfile A v t x) ^ 2)
        (-(fderiv ℝ (fun y => (a y) ^ 2) x v)) τ := by
  intro a b
  have hA : continuumLap a x = continuumLap A (x - τ • v) :=
    continuumLap_translated A profile.matterSmooth v τ x
  have hV : continuumLap b x = continuumLap V (x - τ • v) :=
    continuumLap_translated V profile.regulatorSmooth v τ x
  refine ⟨?_, ?_, ?_⟩
  · rw [hV]
    exact sub_eq_zero.mp (profile.regulatorEq (x - τ • v))
  · intro hx
    unfold standingBohm
    rw [hA]
    exact (standing_madelung_at profile (x - τ • v) hx).1
  · exact translating_density_continuity (fun y => (A y) ^ 2)
      ((profile.matterSmooth.differentiable (by norm_num)).pow 2) v x τ

theorem translating_nonzero_current {A : MacroPoint → ℝ} (hA : A 0 ≠ 0)
    {v : MacroPoint} (hv : v ≠ 0) (τ : ℝ) :
    (translatedProfile A v τ (τ • v)) ^ 2 • v ≠ 0 := by
  have he : translatedProfile A v τ (τ • v) = A 0 := by simp [translatedProfile]
  rw [he]
  exact smul_ne_zero (pow_ne_zero 2 hA) hv

/-- A nonzero velocity gives a nonzero continuum current at the center
of the translated Choquard profile at every time. This is the concrete
moving reference to which a native slow-time bound must be applied. -/
theorem choquard_moving_reference (v : MacroPoint) (hv : v ≠ 0) :
    ∃ A V : MacroPoint → ℝ, ∃ freq C : ℝ,
      StandingWeightedProfile A V freq C ∧
      ∀ τ : ℝ,
        ((translatedProfile A v τ (τ • v)) ^ 2 • v ≠ 0) ∧
        ∀ x, 12 * continuumLap (translatedProfile V v τ) x =
            19 * (translatedProfile A v τ x) ^ 2 ∧
          (translatedProfile A v τ x ≠ 0 →
            translatedProfile V v τ x + standingBohm (translatedProfile A v τ) x = freq) ∧
          HasDerivAt (fun t => (translatedProfile A v t x) ^ 2)
            (-(fderiv ℝ (fun y => (translatedProfile A v τ y) ^ 2) x v)) τ := by
  obtain ⟨a, ha, t₀, L, _, C, _, profile, horigin⟩ := choquard_weighted_standing_profile
  have h0 : choquardMatterProfile a t₀ 0 ≠ 0 := by
    rw [horigin]
    positivity
  exact ⟨_, _, _, _, profile, fun τ => ⟨translating_nonzero_current h0 hv τ,
    fun x => moving_madelung_reference profile v x τ⟩⟩

end
end C19Madelung
