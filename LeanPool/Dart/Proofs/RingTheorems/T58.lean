/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P70.Def
public import LeanPool.Dart.RingProperties.P71.Def

/-! # Database of Ring Theory logic entry 000058 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000058`: "ring is hereditary on the right ⟹ ring is semihereditary on the right".

Both `P70` (hereditary: *every* ideal is projective) and `P71` (semihereditary: every *finitely
generated* ideal is projective) are plain (non-symmetric) `RingProperty`s, and DART states this
rule with the same side (`side = 3`, "on the right") on both the hypothesis and the conclusion.
Following this repo's convention we formalize the left-handed reading; the right-handed statement
`P70.right R → P71.right R` falls out for free at any call site by instantiating `T58` at
`R := Rᵐᵒᵖ`, since `P.right S` is by definition `P.left Sᵐᵒᵖ`.

The implication is pure logical weakening — the semihereditary condition is the hereditary
condition restricted to the finitely generated ideals (no commutativity, no Noetherian/finiteness
assumption is used). -/
@[dart_ring_theorem]
theorem T58 : P70.left R → P71.left R := by
  dsimp [P70, P71]
  exact fun h I _ => h I

end DartLean
