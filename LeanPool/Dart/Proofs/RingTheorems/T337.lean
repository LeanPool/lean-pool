/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P125.Def
public import LeanPool.Dart.Proofs.RingProperties.P128.Def
public import LeanPool.Dart.Proofs.RingTheorems.T1
public import LeanPool.Dart.Proofs.RingTheorems.T112
public import LeanPool.Dart.Proofs.RingTheorems.T195
public import LeanPool.Dart.Proofs.RingTheorems.T325

/-! # Database of Ring Theory logic entry 000337 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000337` (no citation recorded upstream): *"ring is Jacobson AND ring is commutative
`===>` ring is rad-nil."*

Raw DART: `hyps = ring_deduced("has",0,125) AND ring_deduced("has",0,1)`,
`concs = ring_deduced("has",0,128)`, all side code `0`. `P1` (commutative), `P125` (Jacobson)
and `P128` (rad-nil) are all `SymmetricRingProperty`s, so no `.left`/`.right` decoration is
needed anywhere.

**Chain**, composing four already-proved theorems, exactly the `derived_from` set:

1. `T1` (`LOG_000001`, commutative ⟹ duo on both sides) turns `P1 R` into
   `P84.left R ∧ P84.right R`.
2. `T112` (`LOG_000112`, duo on the left or right ⟹ semicommutative) consumes either disjunct
   to give `P32 R`.
3. `T195` (`LOG_000195`, semicommutative ⟹ 2-primal) turns `P32 R` into `P34 R`.
4. `T325` (`LOG_000325`, 2-primal AND Jacobson ⟹ rad-nil) combines `P34 R` with the given
   `P125 R` to close the goal.

Note `T325`'s own proof actually discards its `P34` hypothesis (Jacobson alone forces
`J(R) = Nil(R)` once commutativity — bundled into `P125`/`P128` being `commutative_only`
properties — is in play), so step 3 above is not load-bearing for *this* rule's truth, only for
literally reproducing the `derived_from` chain. -/
@[dart_ring_theorem]
theorem T337 : P125 R ∧ P1 R → P128 R := by
  rintro ⟨hjac, hcomm⟩
  have hduo := T1 hcomm
  have hsc : P32 R := T112 (Or.inl hduo.1)
  have h2p : P34 R := T195 hsc
  exact T325 ⟨h2p, hjac⟩

end DartLean
