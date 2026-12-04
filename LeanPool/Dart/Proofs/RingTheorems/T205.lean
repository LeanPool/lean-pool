/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P30.Def

/-! # Database of Ring Theory logic entry 000205 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000205`: *"ring is top simple Artinian `===>` ring is top simple."*

Raw rule: `app = "ring"`, `active = true`, `variety = 0` (implication),
`hyps = ring_deduced("has", 0, 30)`, `concs = ring_deduced("has", 0, 29)`. Both side codes are
`0`: `PROP_000029` and `PROP_000030` are `symmetric: true` in DART and are
`SymmetricRingProperty`s here, so no left/right variant is involved.

Unfolding this repo's definitions:

* `P30 R` ("top simple Artinian") = `IsSimpleRing (R ⧸ J(R)) ∧ IsArtinianRing (R ⧸ J(R))`;
* `P29 R` ("top simple") = `IsSimpleRing (R ⧸ J(R))`.

So the rule is the first projection of that conjunction — `P30`'s `Def.lean` was written as
exactly `P29`'s predicate conjoined with `P24`'s ("semilocal", i.e. `R ⧸ J(R)` Artinian). This
is not a formalization artifact that trivializes a substantive rule: "top simple Artinian" is by
definition "top simple" plus an Artinian condition on the same quotient, and DART's own
`LOG_000176` (formalized here as `T176`) treats `PROP_000030` the same way. Dropping the
Artinian conjunct is genuinely all that happens. -/
@[dart_ring_theorem]
theorem T205 : P30 R → P29 R := by
  dsimp [P29, P30]
  exact And.left

end DartLean
