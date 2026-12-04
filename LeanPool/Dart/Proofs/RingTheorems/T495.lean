/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P160.Def
public import LeanPool.Dart.Proofs.RingProperties.P161.Def

/-! # Database of Ring Theory logic entry 000495 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000495`: "ring is complete discrete valuation ring ===> ring is discrete
valuation ring".

Both `P161` and `P160` are built with `SymmetricRingProperty.ofCommRingProperty`, and
`P161`'s predicate is literally `P160`'s together with the extra adic-completeness clause,
so the rule is the projection that forgets completeness. -/
@[dart_ring_theorem]
theorem T495 : P161 R → P160 R := by
  dsimp [P160, P161]
  rintro ⟨hcomm, hdom, hdvr, -⟩
  exact ⟨hcomm, hdom, hdvr⟩

end DartLean
