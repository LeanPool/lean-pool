/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P108.Def

/-! # Database of Ring Theory logic entry 000091 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000091`: "ring is self-injective on the right ===> ring is FI-injective on the right"
(`P80 ⟹ P108`).

Per this repo's left-handed convention both sides are read on the **left**: `P80` is
`Module.Injective R R` (left self-injective) and `P108` says that whenever `f : T →ₗ[R] R` is
defined on a *left* ideal `T` and has finitely generated range, `f` extends to an endomorphism of
`R`. DART's literal right-handed reading is this theorem instantiated at `R := Sᵐᵒᵖ`.

After unfolding `P108` the conclusion is an instance of **Baer's criterion**: `Module.Baer R R`
is by definition `∀ (I : Ideal R) (g : I →ₗ[R] R), ∃ g' : R →ₗ[R] R, ∀ x ∈ I, g' x = g ⟨x, _⟩`,
which is exactly `IdealHomExtension.Extends`. So `Module.Baer.of_injective` closes it, and the
finite-generation hypothesis on `LinearMap.range f` is simply not needed — self-injectivity gives
the extension for *every* left ideal and *every* map, finitely generated range or not.

The `[Small.{u} R]` side condition of `Module.Baer.of_injective` is discharged automatically:
the module is `R` itself, so `small_self` applies. -/
@[dart_ring_theorem]
theorem T91 : P80.left R → P108.left R := by
  dsimp [P80, P108]
  intro h T f _
  exact Module.Baer.of_injective h T f

end DartLean
