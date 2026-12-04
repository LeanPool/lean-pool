/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P172.Def

/-! # Database of Ring Theory logic entry 000524 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T524 : P173 R ∧ P8 R ↔ P172 R := by
  dsimp [P8, P172, P173]
  constructor
  · rintro ⟨⟨hcomm, hval⟩, hdom⟩
    exact ⟨hcomm, ⟨hcomm, hval⟩, hdom⟩
  · rintro ⟨hcomm, ⟨_, hval⟩, hdom⟩
    exact ⟨⟨hcomm, hval⟩, hdom⟩

end DartLean
