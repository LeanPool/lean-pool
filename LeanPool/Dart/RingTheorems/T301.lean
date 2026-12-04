/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P2.Def
public import LeanPool.Dart.RingProperties.P54.Def

/-! # Database of Ring Theory logic entry 000301 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T301 : P54 R ↔ P1 R ∧ P2 R := by
  dsimp [P1, P2, P54]
  refine ⟨fun h ↦ ?_, fun ⟨hmul, hdiv⟩ ↦ ?_⟩
  · refine ⟨⟨⟨h.mul_comm⟩⟩, h.nontrivial, fun a ha ↦ ?_⟩
    simpa [isUnit_iff_exists, h.mul_comm] using h.mul_inv_cancel ha
  · exact {
      exists_pair_ne := nontrivial_iff.mp hdiv.nontrivial,
      mul_comm x y := mul_comm' x y,
      mul_inv_cancel ha := isUnit_iff_exists_inv.mp (hdiv.forall_isUnit _ ha)
    }

end DartLean
