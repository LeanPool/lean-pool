/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T100033

/-! # `T631` — not finite right uniform dimension ⟹ right uniform dimension ∞

DART `LOG_000631`: *"ring is not finite uniform dimension on the right ===> has uniform dimension
$\infty$ on the right"* (no citation; by definition). This is one direction of `T100033` (an `↔`,
whose converse is not derivable from DaRT's base). -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- DART `LOG_000631` (side codes `¬3 ⟹ 3`): `T100033` for `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T631 : ¬ P85.right R → udim Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  (T100033 (R := Rᵐᵒᵖ)).mp

end DartLean
