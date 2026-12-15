/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P177.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P176.Def
public import LeanPool.Dart.Proofs.RingTheorems.T390
public import LeanPool.Dart.Proofs.RingTheorems.T553
public import LeanPool.Dart.Proofs.RingTheorems.T558

/-! # Database of Ring Theory logic entry 000554 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000554`: "ring is semi-Artinian on the right AND ring is self-injective on the left
or right ===> ring is semi-Noetherian on the left".

**Sidedness (a mixed-side rule).** `PROP_000177` (semi-Artinian) carries DART side code `3`, i.e.
`.right` directly; `PROP_000080` (self-injective) carries side code `4` ("on the left or right"),
i.e. `.left R ∨ .right R`; `PROP_000176` (semi-Noetherian) carries side code `2`, i.e. `.left`
directly. The rule is `P177.right R ∧ (P80.left R ∨ P80.right R) → P176.left R`.

**Chain.**

* `T553` (itself a chain-derived rule for `LOG_000553`) turns the hypothesis directly into
  `P82.left R` (`R` is left perfect).
* The `perfect ⟹ left max ring` half of `T390` (`T390_perfect_imp_max`, Nakayama for a left
  T-nilpotent radical) turns that into `R` being a left max ring, `P148.left R`.
* `T558` (a left max ring is left semi-Noetherian, the "module = a nonzero left ideal" special
  case of the max-ring condition) finishes: `P148.left R → P176.left R`.

The statement matches `P177.right R ∧
(P80.left R ∨ P80.right R) → P82.left R → P148.left R → P176.left R`. -/
@[dart_ring_theorem]
theorem T554 : P177.right R ∧ (P80.left R ∨ P80.right R) → P176.left R := fun h =>
  T558 (T390_perfect_imp_max (T553 h))

end DartLean
