/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P95.Def

/-! # Database of Ring Theory logic entry 000090 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000090`: "ring is self-injective on the right ===> ring is principally injective on the
right" (`P80 ⟹ P95`).

DART's side codes are `3` ("on the right") on both properties, which is this repo's `.right`
directly (`.right := toPred Rᵐᵒᵖ` mechanically, independent of which reading is chosen as
`toPred`; see the corrected note in `T417`'s docstring for the general point). The left-handed
core is proved once as `T90_mirror` below and `T90` is that core read at `Rᵐᵒᵖ`.

Once `P95` is unfolded, its conclusion is literally an
instance of **Baer's criterion** applied to the principal ideal `Ideal.span {a}`:
`Module.Baer R R` is by definition `∀ (I : Ideal R) (g : I →ₗ[R] R), ∃ g' : R →ₗ[R] R, ∀ x ∈ I,
g' x = g ⟨x, _⟩`, which is exactly `IdealHomExtension.Extends`. So the proof is
`Module.Baer.of_injective`, the (harder) direction of Baer's criterion saying an injective module
satisfies Baer's condition.

Note that this proves the *stronger* statement (self-injective implies the extension property for
**all** left ideals, not just principal ones); DART's `PROP_000095` only asks for principal ones.

The `[Small.{u} R]` side condition of `Module.Baer.of_injective` is discharged automatically:
here the module is `R` itself, so it lives in `R`'s own universe and `small_self` applies. -/
theorem T90_mirror : P80.left R → P95.left R := by
  dsimp [P80, P95]
  intro h a f
  exact Module.Baer.of_injective h _ f

@[dart_ring_theorem]
theorem T90 : P80.right R → P95.right R := T90_mirror (R := Rᵐᵒᵖ)

end DartLean
