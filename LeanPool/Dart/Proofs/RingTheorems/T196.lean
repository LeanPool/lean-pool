/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P47.Def
public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.RingProperties.P52.Def
public import LeanPool.Dart.Proofs.Regular.StableRange

/-! # Database of Ring Theory logic entry 000196 -/

@[expose] public section

namespace DartLean

variable {R : Type u} [Ring R]

/-- The one-sided half of DART `LOG_000196`: an exchange ring whose maximal **left** ideals are
all two-sided (left quasi-duo) is clean.

The mathematics is H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. 37 (1995), 21–31, combined
with W. K. Nicholson, *Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc. 229
(1977). All four steps live in `DartLean/Slop/Regular/StableRange.lean`:

1. `sq_eq_zero_of_quasiDuo` — left quasi-duo makes `R ⧸ J(R)` reduced: each maximal left ideal
   `M` is two-sided, so `a * a ∈ M` forces `a ∈ M` (else `m + c * a = 1` gives
   `a = m * a + c * (a * a) ∈ M`), and `J(R)` is the intersection of the maximal left ideals.
2. `isAbelianRing_of_sq_eq_zero` — a ring without nonzero square-zero elements has all its
   idempotents central.
3. `IsExchange.surjective` — the exchange condition passes to `R ⧸ J(R)`, and
   `isClean_of_isExchange_of_isAbelianRing` — an abelian exchange ring is clean.
4. `IsExchange.exists_isIdempotentElem_map_eq` (idempotents lift out of an exchange ring) plus
   `isClean_of_quotient_jacobson` (units lift modulo `J(R)`) push the clean decomposition back
   up to `R`.

Note that step 3 is where the *strong regularity* of `R ⧸ J(R)` would usually be invoked
(Yu's theorem); for the **clean** conclusion it is not needed — abelian-ness alone suffices. -/
theorem T196_of_left (hex : P47 R) (hqd : P96.left R) : P52 R := by
  have hexR : IsExchange R := hex
  have hexQ : IsExchange (R ⧸ Ring.jacobson R) :=
    hexR.surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have habQ : IsAbelianRing (R ⧸ Ring.jacobson R) :=
    isAbelianRing_of_sq_eq_zero (sq_eq_zero_of_quasiDuo hqd)
  exact isClean_of_quotient_jacobson
    (fun _ hb ↦ hexR.exists_isIdempotentElem_map_eq (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective hb)
    (isClean_of_isExchange_of_isAbelianRing hexQ habQ)

/-- DART `LOG_000196`: *"ring is exchange AND ring is quasi-duo on the left or right ===> ring is
clean."*

`PROP_000047` (exchange) carries side code `0` and is a `SymmetricRingProperty` here, so it
appears as a bare `P47 R`. `PROP_000096` (quasi-duo) carries side code `4`, DART's genuine
*disjunction* "on the left or right", and is `symmetric: false`, so per this repo's convention it
is spelled `P96.left R ∨ P96.right R`. The conclusion `PROP_000052` (clean) is symmetric, which is
what lets the right branch be handled by instantiating the one-sided lemma at `Rᵐᵒᵖ`
(`P96.right R` is by definition `P96.left Rᵐᵒᵖ`, and `P47` transports to `Rᵐᵒᵖ` by its own
`symmetric` field) and transporting the conclusion back along
`SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T196 : P47 R ∧ (P96.left R ∨ P96.right R) → P52 R := by
  rintro ⟨hex, hqd | hqd⟩
  · exact T196_of_left hex hqd
  · exact (SymmetricRingProperty.symmetric_iff R P52).mpr
      (T196_of_left (R := Rᵐᵒᵖ) (P47.symmetric hex) hqd)

end DartLean
