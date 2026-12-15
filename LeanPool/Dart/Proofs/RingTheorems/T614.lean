/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T492
public import LeanPool.Dart.Proofs.RingTheorems.T616

/-! # Database of Ring Theory logic entry 000614 -/

@[expose] public section

universe u

namespace DartLean

/-- DART `LOG_000614`: *"ring is arithmetical AND ring is local ===> ring is uniserial ring on
the right"* (no citation; `symmetric: true`).

An arithmetical ring is commutative with distributive ideal lattice (`T492`), so this is the
commutative case of `T616`.  Commutativity makes the side code immaterial. -/
@[dart_ring_theorem]
theorem T614 {R : Type u} [Ring R] : P159 R ∧ P23 R → P76.right R := fun ⟨h159, h23⟩ =>
  have ⟨hc, hd⟩ := T492.mpr h159
  T616 ⟨h23, hd.elim (RingProperty.left_iff_right_of_isMulCommutative hc).mp id⟩

end DartLean
