/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P73.Def

/-! # Database of Ring Theory logic entry 000487 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000487`: *"ring is nonsingular on the left `<==>` has Left singular ideal
$\{0\}$."* -/
@[dart_ring_theorem]
theorem T487 : P73.left R ↔ singularIdeal R = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot

end DartLean
