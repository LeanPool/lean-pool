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

/-- DART's `LOG_000048`: "ring is unit regular ===> ring is clean" — the **clean-ring corollary**
of Camillo–Khurana, *A characterization of unit regular rings*, Comm. Algebra **29** (2001),
2293–2295, Theorem 1. Their characterization additionally requires a decomposition
`a = e + u` with `aR ∩ eR = 0`. DaRT cites Camillo–Yu, *Exchange rings, units and idempotents*,
Comm. Algebra **22** (1994), 4737–4749, Theorem 5, p. 4741.

`P13 R` is `∀ x, ∃ u : Rˣ, x = x * u * x` and `P52 R` is
`∀ a, ∃ e u, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u`; both are `SymmetricRingProperty`, and
`LOG_000048` uses side code `0` on both sides, so no `.left`/`.right` choice arises.

The proof uses unit regularity to write `a = w * e`
(`IsUnitRegular.exists_unit_mul_isIdempotentElem`) and to deduce stable range one
(`isStableRange1_of_isUnitRegular`). Stable range one passes to the corner `eRe`, where it
supplies the unit used in the clean decomposition. The ambient hypothesis is *not* removable:
by Khurana–Lam (*Clean matrices and unit-regular matrices*, J. Algebra **280** (2004), 683–698)
`![![12, 5], ![0, 0]] ∈ M₂(ℤ)` is a unit-regular element that is not clean, so the element-wise
statement "`w * e` is clean for `w` a unit and `e` idempotent" is false in a general ring. -/
@[dart_ring_theorem]
theorem T48 : P13 R → P52 R := fun h ↦ CamilloKhurana.isClean_of_isUnitRegular h

end DartLean
