/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Defs

/-!
# γ-triples

A *γ-triple* on a complex Hilbert space `K` is a family of three self-adjoint operators
`A₀, A₁, A₂` with spectrum in `{0, 1, 2}` and `A₀ + A₁ + A₂ = γ`. The spectral condition is
stated algebraically as `A (A - 1) (A - 2) = 0`; for a self-adjoint operator this is the same as
spectrum in `{0, 1, 2}` (a standard fact, not needed and not proved here). The definition allows
the zero space, where every real `γ` has a γ-triple; the theorems that use γ-triples require a
nonzero space.
-/

@[expose] public section

namespace OQP34

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A γ-triple: three self-adjoint operators, each with spectrum in `{0, 1, 2}`, summing to
`γ`. -/
def IsGammaTriple (A : Setting → K →L[ℂ] K) (γ : ℝ) : Prop :=
  (∀ x, IsSelfAdjoint (A x)) ∧ (∀ x, A x * (A x - 1) * (A x - 2) = 0) ∧
    ∑ x, A x = (γ : ℂ) • (1 : K →L[ℂ] K)

end OQP34
