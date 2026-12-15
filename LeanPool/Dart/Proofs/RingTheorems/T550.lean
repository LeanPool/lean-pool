/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P100.Def
public import LeanPool.Dart.Proofs.RingTheorems.T549

/-! # Database of Ring Theory logic entry 000550 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000550`: *"ring is not nonzero socle on the right `===>` has Right socle
$\{0\}$."*

The right socle is `socle Rᵐᵒᵖ` (the left socle of the opposite ring), matching
`P100.right R := P100.left Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T550 : ¬ P100.right R → Ring.socle Rᵐᵒᵖ = ⊥ :=
  T549 (R := Rᵐᵒᵖ)

end DartLean
