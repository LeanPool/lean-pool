/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T184
public import LeanPool.Dart.Proofs.RingTheorems.T269

/-! # Database of Ring Theory logic entry 000342 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000342`: "ring is Artinian on the left or right AND ring is commutative AND ring is
serial on the left or right `===>` ring is Frobenius AND ring is commutative".

`P63` (Artinian) and `P77` (serial) carry DART side code `4` ("on the left or right"), spelled
`.left R ∨ .right R`; `P1` (commutative) and `P18` (Frobenius) are `SymmetricRingProperty`s
(side code `0`).

**Chain.** `T269` (`LOG_000269`) proves exactly this rule's three hypotheses imply quasi-Frobenius
(`P19`). `T184` (`LOG_000184`) then upgrades "commutative AND quasi-Frobenius" to Frobenius
(`P18`). The commutative conjunct of the conclusion is simply the (already-available) commutative
hypothesis. -/
@[dart_ring_theorem]
theorem T342 : (P63.left R ∨ P63.right R) ∧ P1 R ∧
    (P77.left R ∨ P77.right R) → P18 R ∧ P1 R := by
  intro h
  have hqf : P19 R := T269 h
  exact ⟨T184 ⟨h.2.1, hqf⟩, h.2.1⟩

end DartLean
