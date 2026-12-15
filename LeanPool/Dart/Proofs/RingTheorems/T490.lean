/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Database of Ring Theory logic entry 000490 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000490`: *"ring is semisimple `<==>` has Left socle $R$."* -/
@[dart_ring_theorem]
theorem T490 : P5 R ↔ Ring.socle R = ⊤ :=
  (socle_eq_top_iff_isSemisimpleRing R).symm

end DartLean
