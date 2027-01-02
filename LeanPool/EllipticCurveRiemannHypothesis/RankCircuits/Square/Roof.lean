/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.HPrime
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-! # Roofs and their primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

/-- Parameters on a finest HX scale `G`. Asymptotic degree laws at `h`,
rebates at `r`. -/
structure Roof (G : Scale) where
  /-- The intermediate scale `h`, strictly between `r` and `G`. -/
  h : Scale
  /-- The scale `r`, strictly between the bottom scale and `h`. -/
  r : Scale
  gaps : ⊥ < r ∧ r < h ∧ h < G
  /-- The positive standard-part real `bar` satisfying `r.Mod bar`. -/
  bar : ℝˢ
  bar_bounds : 0 < bar ∧ r.Mod bar
  /-- The hyperfinite set of primes of the roof, light for the scale `r`. -/
  primes : HFinset hPrimes
  [small : r.Light primes]
  /-- The hyperfinite subset of `primes` giving the paying primes. -/
  pays : HFinset hPrimes
  only {p} : p ∈ pays → p ∈ primes

namespace Roof

attribute [instance] small

variable {G : Scale} (t : Roof G)

attribute [trop_trigger bar] bar_bounds

/-- Trigger the gap facts from the occurrence of `t.r.v`. -/
@[trop_trigger Scale.v] theorem gaps_r :
    1 ≺ t.r.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ₐ[t.h.v] G.v := by rtrop [t.gaps]

/-- Trigger the gap facts from `t.h.v`. -/
@[trop_trigger Scale.v] theorem gaps_h :
    1 ≺ₐ[t.h.v] G.v ∧ 1 ≺ₐ[t.r.v] t.h.v ∧ 1 ≺ t.r.v := by rtrop [t.gaps]

instance primes_light : G.Light t.primes :=
  ⟨by rtrop [t.r.light_mod t.primes]⟩

theorem pays_subset : t.pays ⊆ t.primes := fun _ => t.only

instance pays_small : t.r.Light t.pays := Scale.light_of_subset t.pays_subset
instance pays_light : G.Light t.pays := Scale.light_of_subset t.pays_subset

end Roof
end OAI.NumberTheory.RankCircuits.Square
