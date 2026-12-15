/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def
public import LeanPool.Dart.Proofs.ChainConditions.JonahACCP
public import LeanPool.Dart.Proofs.RingTheorems.T162.BassOmega

/-! # Database of Ring Theory logic entry 000162 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000162`: *"ring is perfect on the right ===> ring is ACC principal on the right"*,
`hyps: ring_deduced("has",3,82)`, `concs: ring_deduced("has",3,88)`, cited to `CITE_000019` =
D. Jonah, *Rings with the minimum condition for principal right ideals have the maximum condition
for principal left ideals*, Math. Z. **113** (1970), 106–112.

Read out with DART's own base definitions, the rule is **same-sided**:

* `PROP_000082` ("perfect") = *"`R` is semilocal and `J(R)` is right T-nilpotent"*, and
  `PROP_000097` pins the order: right T-nilpotent means `rₙ rₙ₋₁ ⋯ r₀ = 0` (reverse index order),
  left T-nilpotent means `r₀ r₁ ⋯ rₙ = 0`.  So side 3 ("on the right") is classical **right
  perfect**, which by **Bass's Theorem P** is the DCC on principal **left** ideals.
* `PROP_000088` ("ACC principal") = ACC on principal **right** ideals, so side 3 is ACC on
  principal right ideals.

So DART's rule reads *"DCC on principal left ideals ⟹ ACC on principal right ideals"*, which is
Jonah's crossed theorem — his title is "minimum condition for principal **right** ideals ⟹
maximum condition for principal **left** ideals", and Bass's theorem crosses sides, so "minimum
condition on principal right ideals" is *left* perfectness.  Both side codes agree.

Stated below in this repo's left-handed mirror (both atoms mirrored together): *"perfect on the
left ⟹ ACC principal on the left"*.  The literal right-handed original is `T162_dart`. -/
@[dart_ring_theorem]
theorem T162 : P82.left R → P88.left R :=
  fun h => (isLeftPerfectRing_iff_isArtinianRing.mpr h).wellFoundedGT_isPrincipal

/-- DART's literal right-handed reading of `LOG_000162`: *"perfect on the right ⟹ ACC principal on
the right"*, obtained from `T162` at `Rᵐᵒᵖ`. -/
theorem T162_dart : P82.right R → P88.right R := T162 (R := Rᵐᵒᵖ)

/-- The same refutation in DART's own orientation, obtained at `Rᵐᵒᵖ`: there is a ring that is
*perfect on the right* in DART's sense (`PROP_000082` side 3, i.e. semilocal with `J(R)` right
T-nilpotent) and fails ACC on principal **left** ideals (`PROP_000088` side 2).  This is exactly
`LOG_000162` as it was recorded before the side code of its conclusion was corrected. -/
theorem T162_dart_crossed_is_false :
    ¬ ∀ (R : Type) [Ring R], P82.right R → P88.left R := fun h =>
  BassOmega.not_P88_right
    (h (↥BassOmega.BassR)ᵐᵒᵖ ((RingProperty.left_iff_right_op _).mp BassOmega.P82_left))

end DartLean
