/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The constant test on the closure and the total mass

For bounded open `Ω`, the Neumann carrier `closure Ω` is compact, so the constant `1` lies in
`C₀(closure Ω, ℝ)`; it is the restriction of the smooth constant function `1`, hence lies in the
step-0 submodule `smoothTestSubmodule .neumann Ω hΩ`. If a finite signed measure `σ` represents a
linear functional `T` on that submodule, then `T` of any test equal to `1` on the carrier is the
total mass `σ univ`, since the vector-measure integral of the constant `1` against `σ` is `σ univ`
(the variation of a signed measure is its finite Jordan total variation).
-/

public section

section M5Helpers

open MeasureTheory

namespace PLaplace

/-- For bounded `Ω` the Neumann carrier `closure Ω` is a compact space. -/
theorem M5_compactSpace_neumann_carrier {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    CompactSpace (Problem.neumann.carrier Ω) :=
  isCompact_iff_compactSpace.mp hΩ.isCompact_closure

/-- The integral of the constant `1` against a signed measure is its total mass. -/
theorem M5_integral_one {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    ∫ᵛ _ : X, (1 : ℝ) ∂<•σ = σ Set.univ := by
  have : IsFiniteMeasure σ.variation := by
    rw [← σ.totalVariation_eq_variation]
    infer_instance
  rw [VectorMeasure.integral_const]
  simp

end PLaplace

end M5Helpers

open MeasureTheory
open scoped ZeroAtInfty

namespace PLaplace

/-- On the compact closure the constant one is a smooth test, and the representing signed mass
of the whole carrier is `T` of it. -/
theorem closure_test_mass_eq_one {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (T : smoothTestSubmodule .neumann Ω hΩ →ₗ[ℝ] ℝ)
    (σ : SignedMeasure (Problem.neumann.carrier Ω))
    (hσ : ∀ φ : smoothTestSubmodule .neumann Ω hΩ,
      T φ = ∫ᵛ x, (φ : C₀(Problem.neumann.carrier Ω, ℝ)) x ∂<•σ) :
    (∃ φ : smoothTestSubmodule .neumann Ω hΩ,
        ∀ x, (φ : C₀(Problem.neumann.carrier Ω, ℝ)) x = 1) ∧
      ∀ φ : smoothTestSubmodule .neumann Ω hΩ,
        (∀ x, (φ : C₀(Problem.neumann.carrier Ω, ℝ)) x = 1) → σ Set.univ = T φ := by
  have := M5_compactSpace_neumann_carrier Ω hΩ
  refine ⟨⟨⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    (ContinuousMap.const _ (1 : ℝ)), Submodule.subset_span ⟨fun _ => 1, by
      unfold Problem.IsSmoothTest
      exact contDiff_const, fun _ => rfl⟩⟩, fun _ => rfl⟩, ?_⟩
  intro φ hφ
  rw [hσ φ, show (fun x => (φ : C₀(Problem.neumann.carrier Ω, ℝ)) x) = fun _ => (1 : ℝ) from
    funext hφ, M5_integral_one]

end PLaplace

end
