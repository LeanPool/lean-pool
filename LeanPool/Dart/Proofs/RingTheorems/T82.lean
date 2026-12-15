/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P78.Def
public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingTheorems.T82.Cofaithful

/-! # Database of Ring Theory logic entry 000082 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000082`: *"ring is pseudo-Frobenius on the right `===>` ring is finitely
pseudo-Frobenius on the right."*

Both `PROP_000078` (pseudo-Frobenius) and `PROP_000079` (finitely pseudo-Frobenius, FPF) are
recorded `symmetric: false`, so both are plain `RingProperty`s and both occurrences are spelled
`.left`, per this repo's left-handed convention. Since the rule is uniformly "on the
right" on both sides, the left-handed reading is DART's statement seen in a mirror and is
faithful.

Unfolded, the hypothesis is `Module.Injective R R ∧ P103.left R` (left self-injective and
finitely cogenerated) and the conclusion is: every finitely generated faithful left `R`-module
`M` admits a surjection `(Fin n → M) →ₗ[R] R`, i.e. is a generator.

This is the Faith–Page theorem that (left) PF rings are (left) FPF. Contrary to the classical
route through injective cogenerators, semiperfectness and trace ideals, the two hypotheses split
the statement cleanly and elementarily (see `DartLean/Slop/RingTheorems/T82/Cofaithful.lean`):

* **finitely cogenerated** ⟹ every faithful `M` is *cofaithful*: `M` faithful says
  `⨅ x : M, ann(x) = ⊥`, an intersection of left ideals, so finite cogeneration produces
  `x₀ … xₙ₋₁ ∈ M` with `⨅ k, ann(xₖ) = ⊥`, i.e. an embedding `R ↪ Mⁿ`, `r ↦ (r • xₖ)ₖ`;
* **left self-injective** ⟹ that embedding splits: extend `id : R →ₗ[R] R` along it to get
  `g : Mⁿ →ₗ[R] R` with `g ∘ j = id`, which is the required surjection.

`Module.Finite`
is not used at all: over a left PF ring *every* faithful left module, finitely generated or not,
is a generator. -/
@[dart_ring_theorem]
theorem T82 : P78.left R → P79.left R := by
  dsimp only [P78, P79]
  rintro ⟨hinj, hfc⟩ M _ _ _ hfaith
  have := hfaith
  exact exists_surjective_of_faithful (R := R) (M := M) hinj hfc

end DartLean
