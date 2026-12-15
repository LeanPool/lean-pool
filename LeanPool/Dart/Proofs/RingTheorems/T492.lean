/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.RingProperties.P159.Def

/-! # Database of Ring Theory logic entry 000492 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000492`: "ring is commutative AND ring is distributive on the left or right
<==> ring is arithmetical".

`P104` ("distributive": the lattice of one-sided ideals satisfies `⊓`-over-`⊔`) is a plain
`RingProperty`, and DART gives it side code 4 ("left or right"), which this repo formalizes as
`P104.left R ∨ P104.right R`. `P159` ("arithmetical") is
  `SymmetricRingProperty.ofCommRingProperty`
applied to exactly the distributivity predicate, so once commutativity is available the
disjunction collapses: `RingProperty.left_iff_right_of_isMulCommutative` turns the right-handed
alternative into the left-handed one. -/
@[dart_ring_theorem]
theorem T492 : P1 R ∧ (P104.left R ∨ P104.right R) ↔ P159 R := by
  dsimp [P1, P104, P159]
  refine ⟨fun ⟨hcomm, hdist⟩ ↦ ⟨hcomm, ?_⟩, fun ⟨hcomm, hdist⟩ ↦ ⟨hcomm, .inl hdist⟩⟩
  rcases hdist with h | h
  · exact h
  · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P104) hcomm).mpr h

end DartLean
