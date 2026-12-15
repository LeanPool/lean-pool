/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P151.Def
public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.Radicals.Periodic

/-! # Database of Ring Theory logic entry 000401 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000401`: "ring is periodic ===> ring is commutative".

This is **Jacobson's commutativity theorem**: if for every `x : R` there is an `n(x) > 1` with
`x ^ n(x) = x`, then `R` is commutative (Jacobson 1945). It is genuine mathematical content, not
a consequence of how the two properties are encoded here — `P151` is the bare statement
`∀ x, ∃ n, 1 < n ∧ x ^ n = x` and `P1` is `IsMulCommutative R`, with nothing shared between them.
Note that the exponent is allowed to depend on `x`, so this is *not* the uniform-exponent
statement that `BooleanRing.toCommRing` covers for `n = 2`.

The proof is in `DartLean/Slop/Radicals/Periodic.lean` as `mul_comm_of_isPeriodicRing`, following
S. W. Dolan, *A proof of Jacobson's theorem*, Canad. Math. Bull. **19** (1976), 59–61 — the
choice-free proof that `Mathlib/RingTheory/LittleWedderburn.lean` lists as future work. Its four
steps are `IsPeriodicRing.exists_hat` (`a ^ (n(a) - 1)` is a central idempotent),
`Periodic.lemma1` (the finite-field operator argument), and the two non-unit-counting descents
`Periodic.lemma3_absurd` and `Periodic.lemma4_absurd`, which end at finite division rings where
`littleWedderburn` applies. -/
@[dart_ring_theorem]
theorem T401 : P151 R → P1 R := by
  dsimp [P151, P1]
  intro h
  exact isMulCommutative_iff.2 (mul_comm_of_isPeriodicRing h)

end DartLean
