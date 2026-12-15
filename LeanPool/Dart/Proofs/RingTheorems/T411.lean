/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P22.Def
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.Proofs.RingProperties.P50.Def
public import LeanPool.Dart.Proofs.RingTheorems.T125
public import LeanPool.Dart.Proofs.RingTheorems.T242
public import LeanPool.Dart.Proofs.RingTheorems.T243

/-! # Database of Ring Theory logic entry 000411 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000411`: "ring is commutative AND ring is strongly π-regular <==> ring is commutative
AND ring is nil radical AND ring is semiregular".

Derived from rules already formalized in this repo. The content is `T243`
(`P46 ∧ P1 ↔ P1 ∧ P22 ∧ P50`, π-regular ∧ commutative ↔ commutative ∧ nil radical ∧
    semiregular);
all that remains is to trade π-regularity (`P46`) for strong π-regularity (`P45`) on the left-hand
side, which is exactly the commutative-case equivalence of the two:

* `T125` (`P45 → P46`) gives the forward trade, and needs no commutativity;
* `T242` (`P46 ∧ P1 → P45`) gives the reverse one, and does use it. -/
@[dart_ring_theorem]
theorem T411 : P1 R ∧ P45 R ↔ P1 R ∧ P22 R ∧ P50 R := by
  constructor
  · rintro ⟨h₁, h₄₅⟩
    exact T243.mp ⟨T125 h₄₅, h₁⟩
  · intro h
    exact ⟨h.1, T242 (T243.mpr h)⟩

end DartLean
