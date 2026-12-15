/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P30.Def

/-! # Database of Ring Theory logic entry 000262 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000262`: *"ring is top simple Artinian `===>` ring is semilocal."*

Raw rule: `app = "ring"`, `active = true`, `variety = 0` (implication),
`hyps = ring_deduced("has", 0, 30)`, `concs = ring_deduced("has", 0, 24)`. Both side codes are
`0`: `PROP_000024` and `PROP_000030` are `symmetric: true` in DART and are
`SymmetricRingProperty`s here, so no left/right variant is involved.

Unfolding this repo's definitions:

* `P30 R` ("top simple Artinian") = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`;
* `P24 R` ("semilocal") = `IsArtinianRing (R ⧸ J(R))`.

So the rule is the *second* projection of that conjunction, exactly mirroring `T205`
(`LOG_000205`, "top simple Artinian ⟹ top simple"), which is the first projection. `P30`'s
`Def.lean` was written as `P29`'s predicate ("top simple") conjoined with `P24`'s ("semilocal");
that is not a formalization artifact trivializing a substantive rule — "top simple Artinian" is
by definition "top simple" plus the Artinian condition on the same quotient `R ⧸ J(R)`, and
"semilocal" in the general (noncommutative) setting DART uses *is* the statement that `R ⧸ J(R)`
is Artinian (equivalently semisimple, since `R ⧸ J(R)` is semiprimitive). DART's own
`LOG_000176` (formalized as `T176`) treats `PROP_000030` the same way. Dropping the simplicity
conjunct is genuinely all that happens.

Once `P30` is unfolded there is nothing left to prove.

The implication holds for arbitrary (possibly
noncommutative, possibly trivial) unital rings, with no commutativity, Noetherian-ness, or
nontriviality assumption. -/
@[dart_ring_theorem]
theorem T262 : P30 R → P24 R := by
  dsimp [P24, P30]
  exact And.right

end DartLean
