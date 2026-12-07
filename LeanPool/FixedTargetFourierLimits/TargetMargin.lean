/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! Target Margin for the selected C153 scope. -/

@[expose] public section

open Filter
open scoped Topology

namespace C153TargetMargin

/-- A strict margin for any real and imaginary logarithm components whose real part
has zero derivative at the origin. This is the local asymptotic interface used
by the DRE1 sector exclusion; no assertion about a physical transfer function
or sectors is made here. -/
theorem margin_tendsto_zero
    (f g : ℝ → ℝ) (θ C : ℕ → ℝ)
    (hf0 : f 0 = 0) (hfd : HasDerivAt f 0 0)
    (hg0 : g 0 = 0) (hgc : ContinuousAt g 0)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθne : ∀ᶠ n in atTop, θ n ≠ 0)
    (hCθ : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => C n * θ n))) :
    Tendsto (fun n => C n * (-f (θ n)) + |g (θ n)|) atTop (𝓝 0) := by
  have hθpunct : Tendsto θ atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ, hθne⟩
  have hquot : Tendsto (fun n => f (θ n) / θ n) atTop (𝓝 0) := by
    have hs := hfd.tendsto_slope.comp hθpunct
    simpa only [Function.comp_def, slope_def_field, hf0, sub_zero] using hs
  have hquotneg : Tendsto (fun n => -(f (θ n) / θ n)) atTop (𝓝 0) := by
    simpa using hquot.neg
  have hprod : Tendsto (fun n => (C n * θ n) * (-(f (θ n) / θ n)))
      atTop (𝓝 0) := by
    exact Filter.isBoundedUnder_le_mul_tendsto_zero hCθ hquotneg
  have hreal : Tendsto (fun n => C n * (-f (θ n))) atTop (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [hθne] with n hn
    field_simp [hn]
  have himag : Tendsto (fun n => |g (θ n)|) atTop (𝓝 0) := by
    simpa [hg0] using (hgc.tendsto.comp hθ).abs
  simpa using hreal.add himag

theorem eventual_strict_margin
    (f g : ℝ → ℝ) (θ C : ℕ → ℝ)
    (hf0 : f 0 = 0) (hfd : HasDerivAt f 0 0)
    (hg0 : g 0 = 0) (hgc : ContinuousAt g 0)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθne : ∀ᶠ n in atTop, θ n ≠ 0)
    (hCθ : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => C n * θ n))) :
    ∀ᶠ n in atTop, C n * (-f (θ n)) + |g (θ n)| < 2 * Real.pi := by
  exact (margin_tendsto_zero f g θ C hf0 hfd hg0 hgc hθ hθne hCθ).eventually
    (eventually_lt_nhds (by positivity))

/-- A local maximum supplies the zero derivative needed above, via Fermat's theorem. -/
theorem eventual_strict_margin_of_local_max
    (f g : ℝ → ℝ) (θ C : ℕ → ℝ) (d : ℝ)
    (hf0 : f 0 = 0) (hmax : IsLocalMax f 0)
    (hfd : HasDerivAt f d 0)
    (hg0 : g 0 = 0) (hgc : ContinuousAt g 0)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθne : ∀ᶠ n in atTop, θ n ≠ 0)
    (hCθ : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => C n * θ n))) :
    ∀ᶠ n in atTop, C n * (-f (θ n)) + |g (θ n)| < 2 * Real.pi := by
  have hd : d = 0 := hmax.hasDerivAt_eq_zero hfd
  exact eventual_strict_margin f g θ C hf0 (hd ▸ hfd) hg0 hgc hθ hθne hCθ

/-- The local nonpositivity form, matching `log |T(e^{iθ})| ≤ 0`. -/
theorem eventual_strict_margin_of_nonpos
    (f g : ℝ → ℝ) (θ C : ℕ → ℝ) (d : ℝ)
    (hf0 : f 0 = 0)
    (hfn : ∀ᶠ x in 𝓝 (0 : ℝ), f x ≤ 0)
    (hfd : HasDerivAt f d 0)
    (hg0 : g 0 = 0) (hgc : ContinuousAt g 0)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθne : ∀ᶠ n in atTop, θ n ≠ 0)
    (hCθ : IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => C n * θ n))) :
    ∀ᶠ n in atTop, C n * (-f (θ n)) + |g (θ n)| < 2 * Real.pi := by
  have hmax : IsLocalMax f 0 := by
    simpa only [IsLocalMax, IsMaxFilter, hf0] using hfn
  exact eventual_strict_margin_of_local_max f g θ C d hf0 hmax hfd hg0 hgc hθ hθne hCθ


end C153TargetMargin
