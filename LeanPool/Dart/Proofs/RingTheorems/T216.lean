/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Injectivity.OrthogonalFinite
public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.RingProperties.P85.Def

/-! # Database of Ring Theory logic entry 000216 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000216`: "ring is orthogonally finite AND ring is self-injective on the right ===> ring
is finite uniform dimension on the right".

Self-injectivity (`P80`) and finite uniform dimension (`P85`) are read *left*-handedly per this
repo's convention; orthogonal finiteness (`P39`) is a `SymmetricRingProperty`. So this is the
exact mirror of DART's statement.

Unfolded, the goal is: given that `R` has no infinite family of nonzero orthogonal idempotents
and that `R` is injective as a left module over itself, there is no `ℕ`-indexed family of
nonzero left ideals whose sum is direct.

**Proof.** Orthogonal finiteness splits `1` into a finite orthogonal family of *primitive*
idempotents `e₁, …, e_k` (`exists_splitsIntoPrimitives_one`), so `R = R e₁ ⊕ ⋯ ⊕ R e_k`. Each
`R eᵢ` is a direct summand of the injective module `R`, hence injective, and is indecomposable
because `eᵢ` is primitive; an indecomposable injective module is uniform. So `R` is a finite
direct sum of uniform left ideals, which bounds the length of every independent family of
nonzero left ideals by `k`.

This is shorter than the textbook route (Lam, *Lectures on Modules and Rings*, GTM 189, §6C and
§19; Goodearl–Warfield Ch. 5), which orthogonalizes idempotents extracted from the injective
hulls of a given independent family by a dependent-choice recursion. The whole argument lives in
`DartLean/Slop/Injectivity/OrthogonalFinite.lean`
(`OrthogonalFinite.hasFiniteUniformDimension_of_orthogonallyFinite`). -/
@[dart_ring_theorem]
theorem T216 : P39 R ∧ P80.left R → P85.left R := fun ⟨horth, hinj⟩ =>
  OrthogonalFinite.hasFiniteUniformDimension_of_orthogonallyFinite horth hinj

end DartLean
