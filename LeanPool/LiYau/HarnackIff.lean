/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.HarnackConverse

/-!
# Paper, Lemma `Harnack-form`: the equivalence

For `f = log u` on `I × X`, `I = (a,b)`, `0 ≤ a`, with `f` and `∂ₜ f` jointly continuous, the
following are equivalent:
1. for every `t ∈ I`: `f(t,·) ∈ 𝓕_loc` and `Γ(f(t,·)) ≤ δ ∂ₜ f(t,·) + Λ + A/t` a.e.;
2. for all `s < t` in `I` and `x, y ∈ X`:
   `f(s,x) ≤ f(t,y) + (A/δ) log(t/s) + Λ(t-s)/δ + δ d(x,y)²/(4(t-s))`.
-/

@[expose] public section

open MeasureTheory Set

namespace LiYau

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [GeodesicSpace X]

theorem LY_iff_harnack (E : EnergyStructure X) {A Λ δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (f f' : ℝ → X → ℝ)
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ioo a b ×ˢ univ))
    (hf' : ContinuousOn (fun p : ℝ × X => f' p.1 p.2) (Ioo a b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (f' t x) t) :
    (∀ t ∈ Ioo a b, E.Floc univ (f t) ∧ ∀ᵐ y ∂E.μ, E.Γ (f t) y ≤ δ * f' t y + Λ + A / t) ↔
    (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t → ∀ x y : X,
      f s x ≤ f t y + harnackGap A Λ δ s t (dist x y)) :=
  ⟨fun hLY _ hs _ ht hst x y => harnack_of_LY E hδ ha f f' hf hf' hderiv hLY hs ht hst x y,
   fun hH _ ht => LY_of_harnack f f' E hδ ha hf' hderiv hH ht⟩

end LiYau
