/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Statements for the zeros of the Riemann zeta function and Dirichlet L-functions. -/

@[expose] public section

namespace GRH

/-- Apart from the trivial zeros and the pole, the zeros of ζ lie on the critical line. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ (s : ℂ), riemannZeta s = 0 → (¬ ∃ (index : ℕ), s = -2 * (↑index + 1)) →
    s ≠ 1 → s.re = 1 / 2

/-- In the open half-plane to the right of the critical line, Dirichlet L-functions
are nonzero outside the pole of a principal character. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (character : DirichletCharacter ℂ modulus) (s : ℂ),
    1 / 2 < s.re → (character ≠ 1 ∨ s ≠ 1) →
      DirichletCharacter.LFunction character s ≠ 0

/-- Dirichlet L-functions have their zeros in the open critical strip on the critical line. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (character : DirichletCharacter ℂ modulus) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction character s = 0 → s.re = 1 / 2

/-- The critical-line statement for primitive Dirichlet characters. -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (character : DirichletCharacter ℂ modulus),
    character.IsPrimitive → ∀ (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction character s = 0 → s.re = 1 / 2

end GRH
