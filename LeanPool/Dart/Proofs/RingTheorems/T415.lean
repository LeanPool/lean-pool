/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingTheorems.T425

/-! # Database of Ring Theory logic entry 000415 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000415`: "ring is uniserial domain on the right `===>` ring is uniserial ring on
the right".

`P154` ("uniserial domain") is *defined* in `DartLean/Slop/RingProperties/P154/Def.lean` as
`IsDomain R ∧ P76.left R` (`P76` = "uniserial"), which `T425` (`LOG_000425`) records as the
`Iff.rfl` fact `P8 R ∧ P76.left R ↔ P154.left R`. Instantiating `T425` at `Rᵐᵒᵖ` and taking the
second component of the forward direction gives exactly this rule's right-handed statement.

The rule is definitional under this repo's encoding
(same remark as `T425`'s docstring). -/
@[dart_ring_theorem]
theorem T415 : P154.right R → P76.right R := fun h => ((T425 (R := Rᵐᵒᵖ)).mp h).2

end DartLean
