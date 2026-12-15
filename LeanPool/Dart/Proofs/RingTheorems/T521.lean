/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P170.Def
public import LeanPool.Dart.Proofs.Completion.LinearCompactSemiperfect

/-! # Database of Ring Theory logic entry 000521 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000521`: *"ring is linearly compact on the right `===>` ring is semiperfect."*

**Citation.** DART's chain is `LOG_000521 → CITE_000537` (location `'?'`) `→ PUB_000300` =
Sandomierski, *Linearly compact modules and local Morita duality* (1973).  The mathematics is
older: D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90,
proves the semilocal half in full generality (Prop. 11 + Prop. 12) but the idempotent-lifting half
only for **commutative** rings (Prop. 13).  Neither source is followed here: the proof in
`DartLean/Slop/Completion/LinearCompactSemiperfect.lean` is self-contained and elementary, and in
    particular
does *not* need the Jacobson density theorem that Zelinsky's Prop. 11 runs through.  See that
file's module docstring for both arguments.

**Sides.** `P170` (linearly compact) is a plain `RingProperty` carrying DART side code `3`
("on the right"), transcribed literally as `.right`; `P25` (semiperfect) is a
`SymmetricRingProperty` (side code `0`).  Since no commutativity is available here, `.left` and
`.right` are *not* interchangeable for the hypothesis — but nothing is lost, because
`p25_of_isLinearlyCompact` is proved for an arbitrary ring, so both
`P170.left R → P25 R` and `P170.right R → P25 R` hold; `of_left_or_right_imp` transports the
left-handed lemma to the right-handed statement through `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T521 : P170.right R → P25 R := fun h =>
  SymmetricRingProperty.of_left_or_right_imp
    (P₁ := P170) (P₂ := P25)
    (fun S _ hS => p25_of_isLinearlyCompact ((p170_left_iff_isLinearlyCompact S).mp hS))
    (Or.inr h)

end DartLean
