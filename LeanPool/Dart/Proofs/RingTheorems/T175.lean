/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P28.Def

/-! # Database of Ring Theory logic entry 000175 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000175`: *"ring is primary `<==>` ring is semiprimary AND ring is top simple."*

Raw rule: `variety = 1` (equivalence), `hyps = ring_deduced("has", 0, 28)`,
`concs = ring_deduced("has", 0, 20) AND ring_deduced("has", 0, 29)`. All three side codes are
`0` because `PROP_000020` / `PROP_000028` / `PROP_000029` are all `symmetric: true` in DART, and
all three are `SymmetricRingProperty`s here, so no left/right variant is involved.

* `P20` ("semiprimary") is Mathlib's `IsSemiprimaryRing R`, i.e.
  `IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R)`.
* `P29` ("top simple") is `IsSimpleRing (R ⧸ Ring.jacobson R)`.
* `P28` ("primary") was formalized in `DartLean/Slop/RingProperties/P28/Def.lean` as exactly
  the conjunction `IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ Ring.jacobson R)`.

So — like `T93` and `T105` — this rule is **definitional** once the properties are unfolded:
the proof is `Iff.rfl`. That is not a formalization artifact chosen to make the rule trivial;
it is the standard textbook definition of a *primary ring* (Lam, *A First Course in
Noncommutative Rings*, §23: `R` is primary iff `R ⧸ J(R)` is simple Artinian and `J(R)` is
nilpotent), repackaged. The two readings agree because a simple ring is Artinian exactly when it
is semisimple:

* `P20 ∧ P29` gives `R ⧸ J(R)` semisimple *and* simple, i.e. simple Artinian, plus `J(R)`
  nilpotent — Lam's definition;
* conversely `R ⧸ J(R)` simple Artinian is in particular semisimple, recovering `P20`, and
  simple, recovering `P29`.

DART's own `LOG_000176` ("primary `<==>` nilpotent radical AND top simple Artinian") states the
Lam-style reading directly, and is consistent with this one for the reason just given.

The zero ring is
*not* primary here, since `IsSimpleRing` requires the two-sided-ideal lattice to be nontrivial.
Note also that DART's "primary" is the *noncommutative* notion above, unrelated to Mathlib's
`Ideal.IsPrimary` / commutative-algebra "primary ring" meaning `R` has exactly one minimal prime;
`P28` deliberately formalizes the former. -/
@[dart_ring_theorem]
theorem T175 : P28 R ↔ P20 R ∧ P29 R := Iff.rfl

end DartLean
