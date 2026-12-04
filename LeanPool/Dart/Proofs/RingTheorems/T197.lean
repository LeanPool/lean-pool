/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.Proofs.Regular.AbelianExchange

/-! # Database of Ring Theory logic entry 000197 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- The one-sided half of DART `LOG_000197`: an exchange ring whose maximal **left** ideals are
all two-sided (left quasi-duo) has stable range 1.

The mathematics is H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. 37 (1995), 21–31. The
reduction lives in `DartLean/Slop/Regular/StableRange.lean`:

1. `sq_eq_zero_of_quasiDuo` — left quasi-duo makes `R ⧸ J(R)` reduced: each maximal left ideal
   `M` is two-sided, so `a * a ∈ M` forces `a ∈ M`, and `J(R)` is the intersection of the maximal
   left ideals.
2. `isAbelianRing_of_sq_eq_zero` — a ring with no nonzero square-zero element has all its
   idempotents central.
3. `IsExchange.surjective` — the exchange condition passes to `R ⧸ J(R)`.
4. `isStableRange1_of_quotient_jacobson` — stable range 1 descends along `R ↠ R ⧸ J(R)` because
   units lift modulo the radical.

The remaining step, `AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing`, is proved in
`DartLean/Slop/Regular/AbelianExchange.lean` by a direct computation with the two central exchange
idempotents; it needs neither strong regularity of `R ⧸ J(R)` (Nicholson's Thm 1.7, the route the
literature takes) nor the vanishing of the radical. -/
theorem T197_of_left (hex : P47 R) (hqd : P96.left R) : P27 R := by
  have hexR : IsExchange R := hex
  have hexQ : IsExchange (R ⧸ Ring.jacobson R) :=
    hexR.surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have habQ : IsAbelianRing (R ⧸ Ring.jacobson R) :=
    isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo hqd)
  exact isStableRange1_of_quotient_jacobson
    (AbelianExchange.isStableRange1_of_isExchange_of_isAbelianRing hexQ habQ)

/-- DART `LOG_000197`: *"ring is exchange AND ring is quasi-duo on the left or right ===> ring is
stable range 1."*

Same hypothesis shape as `T196`: `PROP_000047` (exchange, side code `0`, symmetric) as a bare
`P47 R`, and `PROP_000096` (quasi-duo, side code `4`, `symmetric: false`) as the genuine
disjunction `P96.left R ∨ P96.right R`. The conclusion `PROP_000027` (stable range 1) is a
`SymmetricRingProperty` in this repo, so the right branch is the one-sided lemma instantiated at
`Rᵐᵒᵖ`, transported back along `SymmetricRingProperty.symmetric_iff`.

`P27`'s own `symmetric` field (Vaserstein's left-right symmetry of stable range 1) and `P47`'s
(Nicholson's left-right symmetry of the exchange condition) are both proved in
`DartLean/Slop/RingProperties/P27/Def.lean` and `.../P47/Def.lean` respectively, so the right
branch uses only the shared `T197_of_left` content. -/
@[dart_ring_theorem]
theorem T197 : P47 R ∧ (P96.left R ∨ P96.right R) → P27 R := by
  rintro ⟨hex, hqd | hqd⟩
  · exact T197_of_left hex hqd
  · exact (SymmetricRingProperty.symmetric_iff R P27).mpr
      (T197_of_left (R := Rᵐᵒᵖ) (P47.symmetric hex) hqd)

end DartLean
