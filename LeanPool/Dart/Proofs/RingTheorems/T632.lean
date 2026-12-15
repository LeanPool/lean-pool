/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100035

/-! # `T632` — semisimple ⟹ right Loewy length 1

DART `LOG_000632`: *"ring is semisimple ===> has Loewy length 1 on the right"* (no citation). This
is one direction of `T100035` (an `↔`, whose converse is not derivable from DaRT's base). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000632` (side codes `0 ⟹ 3`).  `[Nontrivial R]` is needed: the zero ring is
semisimple with Loewy length `0`. -/
@[dart_ring_theorem]
theorem T632 [Nontrivial R] : P5 R → loewyLengthLeft Rᵐᵒᵖ = 1 := fun h =>
  (T100035 (R := Rᵐᵒᵖ)).mp (P5.symmetric h)

end DartLean
