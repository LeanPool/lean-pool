/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P13.Def
public import LeanPool.Dart.RingProperties.P52.Def
public import LeanPool.Dart.Proofs.Regular.CamilloKhurana

/-! # Database of Ring Theory logic entry 000048 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000048`: "ring is unit regular ===> ring is clean" — the **Camillo–Khurana
theorem**, V. P. Camillo and D. Khurana, *A characterization of unit regular rings*,
Comm. Algebra **29** (2001), 2293–2295.

`P13 R` is `∀ x, ∃ u : Rˣ, x = x * u * x` and `P52 R` is
`∀ a, ∃ e u, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u`; both are `SymmetricRingProperty`, and
`LOG_000048` uses side code `0` on both sides, so no `.left`/`.right` choice arises.

The proof is in `DartLean/Slop/Regular/CamilloKhurana.lean`. Unit regularity enters **twice**:
    through
the normal form `a = w * e` (`IsUnitRegular.exists_unit_mul_isIdempotentElem`) and — crucially —
through stable range 1 (`isStableRange1_of_isUnitRegular`), which is what makes the corner
`eRe` well enough behaved to produce the idempotent. The ambient hypothesis is *not* removable:
by Khurana–Lam (*Clean matrices and unit-regular matrices*, J. Algebra **280** (2004), 683–698)
`![![12, 5], ![0, 0]] ∈ M₂(ℤ)` is a unit-regular element that is not clean, so the element-wise
statement "`w * e` is clean for `w` a unit and `e` idempotent" is false in a general ring. -/
@[dart_ring_theorem]
theorem T48 : P13 R → P52 R := fun h ↦ CamilloKhurana.isClean_of_isUnitRegular h

end DartLean
