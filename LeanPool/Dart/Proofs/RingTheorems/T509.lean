/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P166.Def

/-! # Database of Ring Theory logic entry 000509 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000509`: *"ring is `h`-local domain `===>` ring is domain."*

Both properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** `P166` is built with `SymmetricRingProperty.ofCommRingProperty` from the predicate
`IsDomain R ∧ IsHLocal R`, so its unfolding is
`∃ _ : IsMulCommutative R, IsDomain R ∧ IsHLocal R`. Discarding the `IsHLocal`
chain condition (and the commutativity witness) leaves exactly `P8 R`.
-/
@[dart_ring_theorem]
theorem T509 : P166 R → P8 R := by
  dsimp [P166, P8]
  rintro ⟨hcomm, hdom, -⟩
  exact hdom

end DartLean
