/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingTheorems.T487

/-! # Database of Ring Theory logic entry 000488 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000488`: *"ring is nonsingular on the right `<==>` has Right singular ideal
$\{0\}$."*

The right singular ideal is `singularIdeal Rᵐᵒᵖ` (the left singular ideal of the opposite ring),
matching `P73.right R := P73.left Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T488 : P73.right R ↔ singularIdeal Rᵐᵒᵖ = ⊥ :=
  T487 (R := Rᵐᵒᵖ)

end DartLean
