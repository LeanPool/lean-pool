/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P68.Def
public import LeanPool.Dart.RingProperties.P69.Def
public import LeanPool.Dart.Proofs.Regular.OreIBN

/-! # Database of Ring Theory logic entry 000053 -/

@[expose] public section

namespace DartLean


variable {R : Type*} [Ring R]

/-- DART `LOG_000053`: a (left) Bezout domain is a (left) Ore domain. Stated per this repo's
left-handed convention (DART states it on the right); `P68` and `P69` are both plain
`RingProperty`s, so the right-handed reading follows by instantiating at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T53 : P68.left R → P69.left R := by
  dsimp [P68, P69]
  rintro ⟨hdom, hbez⟩
  have := hdom
  have := hbez
  refine ⟨hdom, ?_⟩
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, 1, by simp⟩
  · obtain ⟨u, v, hu, huv⟩ :=
      exists_common_left_multiple_of_isBezout r (s : R) (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩

end DartLean
