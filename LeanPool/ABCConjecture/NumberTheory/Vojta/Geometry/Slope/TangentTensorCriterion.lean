/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Geometry.Slope.JacobianControl

/-!
# Tangent tensor bound

Final output of the slope-transfer stage in the proof of A. Applied to a
limit GloballyValuedField built from arithmetic data. For the analytic and algebraic arguments
this is a convenient concrete formulation auxiliary-free: for the explicitly
given tangent unit balls we control all multilinear forms.
-/

open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry

/-- The valuation bound for the tensors of logarithmic tangent spaces. -/
@[expose] public def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι]
      (t : MultilinearMap (RingHom.id K) (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
