/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileQuadraticSpringDifference
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
public import LeanPool.C173.C173NativeFiniteCoordinateGeometry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Adjusted Chart Displacement -/

public section
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace C173.SpringBridge
open C173.Call47

/-- Actual adjusted trap and quartic displacement in the native chart.
The shear coefficient is the true dark variance at the two springs.
Both first jets cancel; one vector comparison gives both bounds. -/
theorem native_spring_actual_adjusted_chart_displacement
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ)
    (χ : ℝ × ℝ → NativeGraphParams) (hSmooth : ContDiffAt ℝ 3 χ (0, κ))
    (hZero : ∀ᶠ k in 𝓝 κ, χ (0, k) = (α, k, 0))
    (hFirst : ∀ᶠ k in 𝓝 κ,
      HasDerivAt (fun g : ℝ => χ (g, k))
        (-(3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)), 0, 1) 0) :
    ∃ ε J : ℝ, 0 < ε ∧ 0 ≤ J ∧ ∀ g k : ℝ, 0 ≤ g → g ≤ ε → |k-κ| ≤ ε →
      |(χ (g, k)).1-(χ (g, κ)).1+
        3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T) * g| ≤ J * g ^
          2*|k-κ| ∧
      |(χ (g, k)).2.2-(χ (g, κ)).2.2| ≤ J * g ^ 2*|k-κ| := by
  let e (k : ℝ) := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  let Ψ (p : ℝ × ℝ) : ℝ × ℝ := ((χ p).1 + e p.2 * p.1, (χ p).2.2)
  have e₀ : e κ = 0 := by simp [e]
  have he : ContDiffAt ℝ 3 e κ :=
    contDiff_const.contDiffAt.mul
      ((nativeProfile_darkVariance_contDiffAt (T := T) hα hκ).sub contDiff_const.contDiffAt)
  have hΞ : ContDiffAt ℝ 3 Ψ (0, κ) := by
    have hA : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => (χ p).1) (0, κ) :=
      contDiffAt_fst.comp (0, κ) hSmooth
    have hU : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => (χ p).2.2) (0, κ) :=
      contDiffAt_snd.comp (0, κ) (contDiffAt_snd.comp (0, κ) hSmooth)
    exact (hA.add ((he.comp (0, κ) contDiffAt_snd).mul contDiffAt_fst)).prodMk hU
  have hΨ₀ : ∀ᶠ k in 𝓝 κ, Ψ (0, k) = (α, 0) := by
    filter_upwards [hZero] with k hk
    change ((χ (0, k)).1 + e k * 0, (χ (0, k)).2.2) = _
    rw [hk, mul_zero, add_zero]
  have hΨ₁ : ∀ᶠ k in 𝓝 κ,
      HasDerivAt (fun g : ℝ => Ψ (g, k)) (0, 1) 0 := by
    filter_upwards [hFirst] with k hk
    have ha := (nativeGraphCoord 0).hasFDerivAt.comp_hasDerivAt 0 hk
    have hu := (nativeGraphCoord 2).hasFDerivAt.comp_hasDerivAt 0 hk
    change HasDerivAt (fun g : ℝ => (χ (g, k)).1) (-(e k)) 0 at ha
    change HasDerivAt (fun g : ℝ => (χ (g, k)).2.2) 1 0 at hu
    have hE : HasDerivAt (fun g : ℝ => e k * g) (e k) 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (e k)
    have hPair := (ha.fun_add hE).prodMk hu
    change HasDerivAt (fun g : ℝ => Ψ (g, k)) (-e k + e k, 1) 0 at hPair
    simpa only [neg_add_cancel] using hPair
  have h0 : Ψ (0, κ) = (α, 0) := hΨ₀.self_of_nhds
  have h1 : deriv (fun g : ℝ => Ψ (g, κ)) 0 = (0, 1) := hΨ₁.self_of_nhds.deriv
  have hj : ∀ᶠ k in 𝓝 κ,
      Ψ (0, k) = Ψ (0, κ) ∧
      deriv (fun t : ℝ => Ψ (t, k)) 0 = deriv (fun t : ℝ => Ψ (t, κ)) 0 := by
    filter_upwards [hΨ₀, hΨ₁] with k hk h'
    exact ⟨hk.trans h0.symm, h'.deriv.trans h1.symm⟩
  obtain ⟨ε, J, heε, hJ, h⟩ := nativeProfile_quadratic_spring_difference hΞ hj
  refine ⟨ε, J, heε, hJ, ?_⟩
  intro g k hg hgε hk
  have hb := h g k hg hgε hk
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  have ha := (le_max_left _ _).trans hb
  have hu := (le_max_right _ _).trans hb
  constructor
  · have eA : (Ψ (g, k)-Ψ (g, κ)).1 =
      (χ (g, k)).1-(χ (g, κ)).1 + e k * g := by
      change (χ (g, k)).1 + e k * g-((χ (g, κ)).1 + e κ * g) = _
      rw [e₀]
      ring
    rwa [eA] at ha
  · exact hu

end C173.SpringBridge
