/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.Socle.Socle
public import LeanPool.Dart.Proofs.RingTheorems.T490

/-! # Database of Ring Theory logic entry 000489 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000489`: *"ring is semisimple `<==>` has Right socle $R$."*

The right socle is `socle Rᵐᵒᵖ` (the left socle of the opposite ring). -/
@[dart_ring_theorem]
theorem T489 : P5 R ↔ Ring.socle Rᵐᵒᵖ = ⊤ :=
  (SymmetricRingProperty.symmetric_iff' R P5).trans (T490 (R := Rᵐᵒᵖ))

end DartLean
