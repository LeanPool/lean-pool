/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.Proofs.RingTheorems.T5
public import LeanPool.Dart.RingTheorems.T107
public import LeanPool.Dart.Proofs.RingTheorems.T232

/-! # Database of Ring Theory logic entry 000345 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000345`: *"ring is commutative AND ring is self-injective on the left or right
`===>` ring is commutative AND ring is stable range 1."*

`PROP_000080` (self-injective) carries DART side code `4` ("on the left or right") in the
hypothesis, so it is formalized as the disjunction `P80.left R ∨ P80.right R`. `P1`
(commutative) and `P27` (stable range 1) both carry side code `0` (`SymmetricRingProperty`s).

**Chain.** Commutative rings are Dedekind-finite: `T5` (`LOG_000005`, `P1 → P42`, commutative
⟹ stably finite) followed by `T107` (`LOG_000107`, `P42 → P41`, stably finite ⟹ Dedekind
finite) turns the `P1` hypothesis into `P41`. Feeding that `P41` together with the disjunctive
self-injectivity hypothesis into `T232` (`LOG_000232`,
`P41 ∧ (P80.left ∨ P80.right) → P27`) gives `P27` directly. The commutative half of the
conclusion is just the hypothesis `P1` again. -/
@[dart_ring_theorem]
theorem T345 : P1 R ∧ (P80.left R ∨ P80.right R) → P1 R ∧ P27 R := by
  rintro ⟨hcomm, hinj⟩
  refine ⟨hcomm, T232 ⟨T107 (T5 hcomm), hinj⟩⟩

end DartLean
