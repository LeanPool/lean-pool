/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P160.Def
public import LeanPool.Dart.Proofs.RingProperties.P172.Def

/-! # Database of Ring Theory logic entry 000523 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T523 : P160 R → P172 R := by
  dsimp [P160, P172, P173]
  rintro ⟨hcomm, hdom, hdvr⟩
  exact ⟨hcomm, ⟨hcomm, inferInstance⟩, hdom⟩

end DartLean
