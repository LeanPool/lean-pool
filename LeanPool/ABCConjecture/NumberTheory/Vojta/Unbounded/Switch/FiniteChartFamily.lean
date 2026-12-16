/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Switch.DominationCriterion

/-!
# A chart menu

Data for upgrading the Jacobian bound from generated expressions to
an arbitrary finite menu of rational charts. Each chart is a tuple of
nonzero rational functions whose logarithmic Jacobian is nonzero. We
keep these Jacobians up to a common rational factor, independent of
chart (it cancels by the product formula).
-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

/-- A finite family of rational charts with their normalized Jacobian data and test elements. -/
structure Menu (s : Stage) (I A : Type) where
  /-- The algebraically independent coordinates at the bounded-height stage. -/
  x : I → s.K
  independent : AlgebraicIndependent ℚ x
  /-- The alternating functional normalized on the coordinate differentials. -/
  ℓ : Ω[s.K⁄ℚ] [⋀^I]→ₗ[s.K] s.K
  norm : ℓ (D ℚ s.K ∘ x) = 1
  /-- The tuple of functions associated to each rational chart. -/
  f : A → I → s.K
  /-- The Jacobian element associated to each chart relative to the common scale. -/
  J : A → s.K
  /-- The common factor relating each chart's Jacobian element to its logarithmic differential.
  -/
  scale : s.K
  jac (a) : ℓ (dlog ℚ ∘ f a) = scale * J a
  /-- The finite set containing the chart data to be tested upon evaluation. -/
  tests : Finset s.K
  mem_x (k) : x k ∈ tests
  mem_f (a k) : f a k ∈ tests
  mem_J (a) : J a ∈ tests
  mem_scale : scale ∈ tests
  nonzero {t} : t ∈ tests → t ≠ 0
  rational : ∀ t ∈ tests, t ∈ IntermediateField.adjoin ℚ (Set.range x)

namespace Menu
variable {s : Stage} {I A : Type} (m : Menu s I A)

/-- The log absolute value of the chart Jacobian after subtracting its local penalty. -/
def score (i) (v : Place (s.F i)) (a : A) : ℝ :=
  Real.log (v.abv (s.ev (m.J a) i)) -
    ArithmeticJacobian.penalty v (fun k => s.ev (m.f a k) i)

end Menu
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
