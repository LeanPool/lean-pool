/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173ObservedDensity
public import LeanPool.C173.C173RootStrongSlopeBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! # Pointwise posterior root derivative at a physical one-sided parameter -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call47
open RootDensity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem hasDerivWithinAt_integral_of_dominated_slopes {s : Set ℝ} {a : ℝ}
    {f : ℝ → Ω → ℝ} {D A : Ω → ℝ}
    (hf : ∀ t, Integrable (f t) μ) (hA : Integrable A μ)
    (hd : ∀ᵐ x ∂μ, HasDerivWithinAt (fun t ↦ f t x) (D x) s a)
    (hb : ∀ᶠ t in 𝓝[s \ {a}] a, ∀ᵐ x ∂μ, ‖slope (fun z ↦ f z x) a t‖ ≤ A x) :
    HasDerivWithinAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, D x ∂μ) s a := by
  let Q (t : ℝ) (x : Ω) := slope (fun z ↦ f z x) a t
  have hm (t : ℝ) : AEStronglyMeasurable (Q t) μ :=
    (((hf t).sub (hf a)).aestronglyMeasurable).const_smul (t-a)⁻¹
  have hEq (t : ℝ) : slope (fun z ↦ ∫ x, f z x ∂μ) a t = ∫ x, Q t x ∂μ := by
    change (t-a)⁻¹ • ((∫ x, f t x ∂μ) - (∫ x, f a x ∂μ)) =
      ∫ x, (t-a)⁻¹ • (f t x-f a x) ∂μ
    rw [← integral_sub (hf t) (hf a), ← integral_smul]
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun t ↦ Q t x) (𝓝[s \ {a}] a) (𝓝 (D x)) :=
    hd.mono (fun _ hx ↦ hasDerivWithinAt_iff_tendsto_slope.mp hx)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [show slope (fun t ↦ ∫ x, f t x ∂μ) a = (fun t ↦ ∫ x, Q t x ∂μ) from funext hEq]
  exact tendsto_integral_filter_of_dominated_convergence A (Eventually.of_forall hm) hb hA hLim

/-- Differentiating the square root after marginalizing the likelihood
gives the posterior expectation of the *full* normalized score. This is
a one-sided derivative within the physical parameter set, not an
assumption of a negative-quartic law. The fixed measure `μ` can be the
native conditional law of one observation. -/
theorem hasDerivWithinAt_posterior_root_of_dominated_scores
    {s : Set ℝ} {a : ℝ} {R : ℝ → Ω → ℝ} {S A : Ω → ℝ}
    (hR : ∀ t, Integrable (R t) μ) (hA : Integrable A μ)
    (hra : Measurable (R a)) (hn : ∀ x, 0 ≤ R a x)
    (hpos : 0 < ∫ x, R a x ∂μ)
    (hd : ∀ᵐ x ∂μ, HasDerivWithinAt (fun t ↦ R t x) (R a x * S x) s a)
    (hb : ∀ᶠ t in 𝓝[s \ {a}] a, ∀ᵐ x ∂μ, ‖slope (fun z ↦ R z x) a t‖ ≤ A x) :
    HasDerivWithinAt (fun t ↦ √(∫ x, R t x ∂μ))
      ((√(∫ x, R a x ∂μ)/2) * ∫ x, S x ∂posterior μ (fun x ↦ ENNReal.ofReal (R a x)))
      s a := by
  have h := (hasDerivWithinAt_integral_of_dominated_slopes hR hA hd hb).sqrt hpos.ne'
  have hPost := posterior_integral_score μ hra.ennreal_ofReal
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top (r := R a x)) S
  simp_rw [ENNReal.toReal_ofReal (hn _)] at hPost
  rw [← ofReal_integral_eq_lintegral_ofReal (hR a) (Eventually.of_forall hn),
    ENNReal.toReal_ofReal hpos.le] at hPost
  refine h.congr_deriv ?_
  rw [hPost]
  have hsqrt : 0 < √(∫ x, R a x ∂μ) := Real.sqrt_pos.2 hpos
  let r := ∫ x, R a x ∂μ
  let v := ∫ x, R a x * S x ∂μ
  change v / (2 * √r) = √r / 2 * (v / r)
  have h0 : 0 < r := hpos
  have hs : 0 < √r := hsqrt
  field_simp [hs.ne', h0.ne']
  nlinarith only [congrArg (fun z ↦ v*z) (Real.sq_sqrt h0.le)]

end C173.Call47
