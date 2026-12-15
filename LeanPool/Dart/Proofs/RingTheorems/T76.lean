/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P18.Def

/-! # Database of Ring Theory logic entry 000076 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000076` (`variety = 0`, `app = "ring"`, `active = true`):
"ring is Frobenius **===>** ring is quasi-Frobenius".

Raw DART: `hyps = ring_deduced("has", 0, 18)`, `concs = ring_deduced("has", 0, 19)`. Both side
codes are `0` (non-chiral: DART flags `PROP_000018` and `PROP_000019` as `symmetric`), and both
properties are `SymmetricRingProperty`s in this repo, so no `.left`/`.right` suffix is involved.

The implication is *definitional* here, and deliberately so: this repo formalizes DART's
`PROP_000018` ("Frobenius") as its own DART definition spells it — *"`R` is quasi-Frobenius and
the (left) socle is isomorphic to `R/J(R)`"* — i.e.

```
P18 R := P19 R ∧ Nonempty (↥(socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R))
```

so `LOG_000076` is exactly the first projection of that conjunction. There is no hidden content:
DART's own definition of Frobenius already names quasi-Frobenius as a conjunct, and the rule
records that fact. (The mathematical content of "Frobenius" over "quasi-Frobenius" is entirely in
the socle isomorphism, which this rule discards.)

## Dependencies

`P18.symmetric` and `P19.symmetric` are both proved
(the Nakayama permutation lives in `DartLean/Slop/Injectivity/NakayamaPermutation.lean`), so
`#print axioms T76` reports only `propext, Classical.choice, Quot.sound`. The proof term itself
is `And.left`. -/
@[dart_ring_theorem]
theorem T76 : P18 R → P19 R := fun h => h.1

end DartLean
