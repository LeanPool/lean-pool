/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CondMeanTowerAux

/-!
# `condMean` is the conditional expectation on the inputs in `I`

Source: Part V, Section 4.2 ("conditioning on `I` integrates exactly the coordinates outside `I ∩
N`. This follows by product integration for
products of bounded functions and then by `L¹` approximation"), Part V, Section 7.1 ("Condition on
all central observations on the translate … Taking
expectations proves the assertion") and Part V, Section 7.1 ("Given all central observations the
list is fixed, so linearity gives a conditional expected
normalized excess"). Generic. For the product law of a world with iid weights and any region `I ⊆
ℝ²` of input locations: if `H` is
integrable and `G` is bounded, measurable and depends only on the inputs located in `I` (`G
(mergeWorld I x y) = G x`), then
`E[G · H] = E[G · condMean P I H]`. Proof: the map `(x, y) ↦ mergeWorld I x y` pushes `worldLaw ⊗
worldLaw` to `worldLaw`
(independent coordinates with common marginals), `G x = G (mergeWorld I x y)`, Fubini.
Used by `chainBoxExcess_lower` (to bound `E[1{Γ = l} · journey excess]` by the conditional mean
bound of `gridJourney_condMean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- `E[G H] = E[G · E[H | 𝓕_I]]` for `G` depending only on the inputs in `I` (Part V, Sections 4.2
and 7.1).
-/
theorem condMean_tower
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (I : Set Plane)
    (H G : World U Λ → ℝ) :
    letI := worldMeasurableSpace U Λ
    Integrable H (worldLaw P U Λ) → Measurable G → (∃ C : ℝ, ∀ x, |G x| ≤ C) →
    (∀ x y, G (mergeWorld I x y) = G x) →
    ∫ x, G x * H x ∂(worldLaw P U Λ) = ∫ x, G x * condMean P I H x ∂(worldLaw P U Λ) := by
  exact CondMeanTowerAux.integral_mul_condMean_eq P F hPF U I H G

end AhlbergHoffman.Strict.Improvement
