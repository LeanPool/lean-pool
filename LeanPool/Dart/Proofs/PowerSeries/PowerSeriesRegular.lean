/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PowerSeries.PowerSeriesJacobson
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Power series rings: regularity dies, cleanness survives

Two opposite bulk mechanisms for the `MP14` ("passes to power series rings") column, both driven
by the single fact that the ideal `(X) = ker (constantCoeff)` of `R⟦X⟧` is contained in
`J(R⟦X⟧)` (`DartLean/Slop/PowerSeries/PowerSeriesJacobson.lean`) while `X` itself is neither zero
    nor
nilpotent, *and* that `constantCoeff : R⟦X⟧ →+* R` has a ring-hom section `C : R →+* R⟦X⟧`.

**Negative half — every "regular" flavour dies.** `X` is a nonunit whose powers strictly decrease
in order, so `Xⁿ` is never of the form `X^m * y` for `m > n`
(`X_pow_ne_X_pow_mul`). This single lemma refutes von Neumann regularity, unit regularity,
strong regularity, π-regularity and strong π-regularity of `R⟦X⟧` at once, for **every**
nontrivial `R` — a field is already a witness.

**Positive half — every "clean/exchange" flavour survives.** Since `constantCoeff` is a surjection
onto `R` with a section and with kernel inside the radical, `R⟦X⟧` behaves exactly like a ring
which is "`R` plus radical": units are detected on the constant coefficient
(`PowerSeries.isUnit_iff_constantCoeff`), idempotents lift along `C` with no work at all, and
`R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)` (`powerSeriesQuotJacobsonEquiv`). This is exactly the situation of
Nicholson's lifting theorem (*Lifting idempotents and exchange rings*, Trans. Amer. Math. Soc.
**229** (1977) 269–278, Prop. 1.6: if `I ⊆ J(R)` and idempotents lift modulo `I` then `R` is
exchange iff `R/I` is), and of Han–Nicholson (*Extensions of clean rings*, Comm. Algebra **29**
(2001) 2589–2595, Prop. 6: `R` clean ⟹ `R⟦x⟧` clean).

`MP14` infrastructure. -/

@[expose] public section

universe u

namespace DartLean

open PowerSeries



variable {R : Type u} [Ring R]

/-! ### The negative half -/

/-- **The single refuter for the whole "regular" family.** In `R⟦X⟧` (any nontrivial ring `R`),
`Xⁿ` is never `Xⁿ * w` for a `w` with vanishing constant coefficient: the `n`-th coefficient of
`Xⁿ * w` is `constantCoeff w = 0`, while `coeff n (Xⁿ) = 1`.

Every equation asserting some flavour of regularity for `X` — `X = X * y * X` (von Neumann /
unit regular), `Xⁿ = X^{n+1} * y` (strongly π-regular), `Xⁿ * x * Xⁿ = Xⁿ` (π-regular) — has this
shape after collecting the tail into `w`. No commutativity is used. -/
theorem X_pow_ne_X_pow_mul [Nontrivial R] (n : ℕ) {w : R⟦X⟧} (hw : constantCoeff w = 0) :
    (X : R⟦X⟧) ^ n ≠ X ^ n * w := by
  intro h
  have h' := congrArg (coeff n) h
  rw [coeff_X_pow_self, coeff_X_pow_mul'] at h'
  simp only [le_refl, ite_true, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hw] at h'
  exact one_ne_zero h'

/-- **A power series ring is never von Neumann regular** (over a nontrivial ring): `X = X * y * X`
puts `X` inside `X · (y * X)` with `y * X` of zero constant coefficient. -/
theorem not_isVonNeumannRegular_powerSeries [Nontrivial R] :
    ¬ IsVonNeumannRegular R⟦X⟧ := by
  intro h
  obtain ⟨y, hy⟩ := h X
  refine X_pow_ne_X_pow_mul (R := R) 1 (w := y * X) (by simp) ?_
  rw [pow_one, ← mul_assoc]
  exact hy

/-! ### The positive half -/

/-- Units of `R⟦X⟧` are detected on the constant coefficient (Mathlib's
`PowerSeries.isUnit_iff_constantCoeff`, restated in the direction always used below). -/
theorem isUnit_powerSeries_of_constantCoeff {f : R⟦X⟧} (h : IsUnit (constantCoeff f)) :
    IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr h

/-- `C e` is an idempotent of `R⟦X⟧` whenever `e` is one of `R` — the (trivial) idempotent-lifting
step along the ring-hom section `C` of `constantCoeff`. -/
theorem IsIdempotentElem.powerSeries_C {e : R} (he : IsIdempotentElem e) :
    IsIdempotentElem (C e : R⟦X⟧) := by
  unfold IsIdempotentElem at he ⊢
  rw [← map_mul, he]

/-- The kernel of `R⟦X⟧ → R ⧸ J(R)` (constant coefficient followed by the quotient map) is exactly
`J(R⟦X⟧)`. -/
theorem ker_quotient_comp_constantCoeff :
    RingHom.ker ((Ideal.Quotient.mk (Ring.jacobson R)).comp (constantCoeff (R := R)))
      = Ring.jacobson R⟦X⟧ := by
  ext f
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_jacobson_powerSeries_iff]

/-- **`R⟦X⟧ ⧸ J(R⟦X⟧) ≅ R ⧸ J(R)`**, for any ring `R`: the constant-coefficient map is surjective
and its composite with `R ↠ R ⧸ J(R)` has kernel exactly `J(R⟦X⟧)`. -/
noncomputable def powerSeriesQuotJacobsonEquiv :
    (R⟦X⟧ ⧸ Ring.jacobson R⟦X⟧) ≃+* (R ⧸ Ring.jacobson R) :=
  (Ideal.quotEquivOfEq (ker_quotient_comp_constantCoeff (R := R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := (Ideal.Quotient.mk (Ring.jacobson R)).comp (constantCoeff (R := R)))
      (Ideal.Quotient.mk_surjective.comp
        (fun r => ⟨C r, constantCoeff_C r⟩)))

end DartLean
