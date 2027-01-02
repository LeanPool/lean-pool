/-
Copyright (c) 2026 Michel Hua, GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Square roots and idempotents modulo an odd `N`

The counts for square roots of one and idempotents adapt GrothendieckArchivesProofs. The product
formula for residues coprime to `N` recovers the count for squares from the GaussArchivesProofs
module `WerkeI_388` (C. F. Gauss, *Disquisitiones Arithmeticae*, art. 333).

For odd `N` and an integer `a` prime to `N`, the number of square roots of `a` in `ℤ/N` is the
product of `1 + (a | p)` over the primes `p ∣ N`. This combines Tau Ceti's count modulo prime
powers with the Chinese remainder theorem. So if `a` is a square modulo `N`, it has `2^ω(N)` square
roots, where `ω(N)` is the number of distinct prime factors of `N`.

In a local ring where `2` is a unit, the only square roots of one are `±1`: the factors `u − 1`
and `u + 1` of `u² − 1` differ by `2`, so one of them is a unit. This applies to `ℤ/pᵏ` for an odd
prime `p`. The case `a = 1` of the count gives `2^ω(N)` square roots of one for odd `N`. When `2`
is a unit, `e ↦ 2e − 1` is a bijection from the idempotents onto the
square roots of one; hence `ℤ/N` also has `2^ω(N)` idempotents for odd `N`. Finally `2^ω(N) = 2`
exactly when `N` is a prime power.

## Main definitions

* `IsIdempotentElem.equivSqEqOne`: for `2` a unit in a commutative ring `R`, the bijection
  `e ↦ 2e − 1` from the idempotents of `R` onto its square roots of one.

## Main statements

* `IsLocalRing.sq_eq_one_iff`: in a local ring with `2` a unit, `u² = 1 ↔ u = 1 ∨ u = −1`.
* `ZMod.sq_eq_one_iff_of_prime_pow`: the same in `ℤ/pᵏ` for an odd prime `p`.
* `ZMod.natCard_sq_eq_one_mul`: the number of square roots of one in `ℤ/mn`, for `m` and `n`
  coprime, is the product of the numbers in `ℤ/m` and in `ℤ/n`.
* `ZMod.natCard_sq_eq_one_prime_pow`: `ℤ/pᵏ` has two square roots of one, `p` odd and `k ≠ 0`.
* `ZMod.natCard_sqrts_eq_prod_jacobiSym_add_one`: for odd `N` and `a` prime to `N`, the number of
  square roots of `a` in `ℤ/N` is the product of `1 + (a | p)` over the primes `p ∣ N`.
* `ZMod.natCard_sqrts_of_odd`: if moreover `a` is a square in `ℤ/N`, this number is `2^ω(N)`.
* `ZMod.natCard_sq_eq_one_of_odd`: `ℤ/N` has `2^ω(N)` square roots of one for odd `N`.
* `ZMod.natCard_isIdempotentElem_of_odd`: `ℤ/N` has `2^ω(N)` idempotents for odd `N`.
* `ArithmeticFunction.two_pow_cardDistinctFactors_eq_two_iff`: `2^ω(N) = 2 ↔ N` is a prime power.
-/

@[expose] public section

open ArithmeticFunction ArithmeticFunction.omega

namespace IsIdempotentElem

variable (R : Type*) [CommRing R]

/-- For `2` a unit in a commutative ring `R`, `e ↦ 2e − 1` is a bijection from the idempotents of
`R` onto its square roots of one, with inverse `u ↦ (u + 1) / 2`. -/
noncomputable def equivSqEqOne (h2 : IsUnit (2 : R)) :
    {e : R // IsIdempotentElem e} ≃ {u : R // u ^ 2 = 1} where
  toFun e := ⟨2 * e.val - 1, by
    have he : e.val * e.val = e.val := e.property
    linear_combination (4 : R) * he⟩
  invFun u := ⟨(u.val + 1) * ↑h2.unit⁻¹, by
    have hu : (2 : R) * ↑h2.unit⁻¹ = 1 := h2.mul_val_inv
    change (u.val + 1) * ↑h2.unit⁻¹ * ((u.val + 1) * ↑h2.unit⁻¹) = (u.val + 1) * ↑h2.unit⁻¹
    linear_combination (↑h2.unit⁻¹ : R) ^ 2 * u.property +
      (u.val + 1) * (↑h2.unit⁻¹ : R) * hu⟩
  left_inv e := Subtype.ext (by
    have hu : (2 : R) * ↑h2.unit⁻¹ = 1 := h2.mul_val_inv
    linear_combination e.val * hu)
  right_inv u := Subtype.ext (by
    have hu : (2 : R) * ↑h2.unit⁻¹ = 1 := h2.mul_val_inv
    linear_combination (u.val + 1) * hu)

@[simp]
theorem equivSqEqOne_apply_coe (h2 : IsUnit (2 : R)) (e : {e : R // IsIdempotentElem e}) :
    (equivSqEqOne R h2 e : R) = 2 * e - 1 :=
  rfl

end IsIdempotentElem

namespace IsLocalRing

/-- In a local ring where `2` is a unit, the only square roots of one are `1` and `−1`. -/
theorem sq_eq_one_iff {R : Type*} [Ring R] [IsLocalRing R] (h2 : IsUnit (2 : R)) {u : R} :
    u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [pow_two]⟩
  have hprod : (u + 1) * (u - 1) = 0 := by
    rw [← mul_self_sub_one, ← pow_two, h, sub_self]
  have hsum : (u + 1) + -(u - 1) = 2 := by
    rw [neg_sub, ← add_sub_assoc, add_assoc, add_sub_cancel_left, one_add_one_eq_two]
  rcases isUnit_or_isUnit_of_isUnit_add (hsum ▸ h2) with hu | hu
  · left
    exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 hprod)
  · right
    have hu' : IsUnit (u - 1) := by simpa using hu.neg
    exact eq_neg_of_add_eq_zero_left ((hu'.mul_left_eq_zero).1 hprod)

end IsLocalRing

namespace ZMod

theorem isUnit_two_of_odd {N : ℕ} (hN : Odd N) : IsUnit (2 : ZMod N) := by
  have := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 hN)
  exact_mod_cast this

/-- In `ℤ/pᵏ`, `p` an odd prime, the only square roots of one are `1` and `−1`. -/
theorem sq_eq_one_iff_of_prime_pow {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : ZMod (p ^ k)) :
    u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact iff_of_true (Subsingleton.elim _ _) (Or.inl (Subsingleton.elim _ _))
  have : NeZero k := ⟨hk.ne'⟩
  exact IsLocalRing.sq_eq_one_iff (isUnit_two_of_odd
    ((Nat.Prime.odd_of_ne_two Fact.out hp).pow))

/-- A ring isomorphism carries the square roots of one onto the square roots of one. -/
private def sqEqOneEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    {u : R // u ^ 2 = 1} ≃ {u : S // u ^ 2 = 1} :=
  e.toEquiv.subtypeEquiv fun u ↦ by
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [← map_pow, ← map_one e, e.injective.eq_iff]

/-- The square roots of one in a product ring are the pairs of square roots of one. -/
private def sqEqOneProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    {u : R × S // u ^ 2 = 1} ≃ {u : R // u ^ 2 = 1} × {u : S // u ^ 2 = 1} :=
  (Equiv.subtypeEquivRight (q := fun u ↦ u.1 ^ 2 = 1 ∧ u.2 ^ 2 = 1)
    fun _ ↦ Prod.ext_iff).trans
    (Equiv.subtypeProdEquivProd (p := fun u : R ↦ u ^ 2 = 1) (q := fun u : S ↦ u ^ 2 = 1))

/-- The number of square roots of one modulo `N` is multiplicative. -/
theorem natCard_sq_eq_one_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card {u : ZMod (m * n) // u ^ 2 = 1} =
      Nat.card {u : ZMod m // u ^ 2 = 1} * Nat.card {u : ZMod n // u ^ 2 = 1} := by
  rw [Nat.card_congr ((sqEqOneEquiv (ZMod.chineseRemainder h)).trans (sqEqOneProdEquiv _ _)),
    Nat.card_prod]

/-- For an odd prime `p` and `k ≠ 0`, there are two square roots of one modulo `pᵏ`.
This is the case `a = 1` of Tau Ceti's Legendre-symbol square-root count. -/
theorem natCard_sq_eq_one_prime_pow {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hk : k ≠ 0) :
    Nat.card {u : ZMod (p ^ k) // u ^ 2 = 1} = 2 := by
  have h := TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp hk (a := 1)
    (by simp)
  rw [legendreSym.at_one] at h
  have e : {u : ZMod (p ^ k) // u ^ 2 = ((1 : ℤ) : ZMod (p ^ k))} = {u : ZMod (p ^ k) // u ^ 2 = 1}
    := by simp
  rw [e] at h
  exact_mod_cast h

/-- An integer prime to `N` is not zero modulo a prime factor of `N`. -/
private theorem intCast_ne_zero_of_isCoprime {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) {a : ℤ}
    (ha : IsCoprime a (N : ℤ)) : (a : ZMod p) ≠ 0 := fun h ↦
  (Nat.prime_iff_prime_int.1 hp).not_isUnit <|
    ha.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h) (Int.natCast_dvd_natCast.2 hpN)

/-- **Square roots modulo an odd number.** For odd `N` and an integer `a` prime to `N`, the number
of square roots of `a` modulo `N` is the product of `1 + (a | p)` over the primes `p ∣ N`. -/
theorem natCard_sqrts_eq_prod_jacobiSym_add_one {N : ℕ} (hN : Odd N) {a : ℤ}
    (ha : IsCoprime a (N : ℤ)) :
    (Nat.card {x : ZMod N // x ^ 2 = a} : ℤ) = ∏ p ∈ N.primeFactors, (jacobiSym a p + 1) := by
  have hN0 : N ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hN
  have hroots : ∀ n : ℕ, Nat.card {x : ZMod n // x ^ 2 = a} =
      Nat.card {x : ZMod n //
        Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℤ) = 0} :=
    fun n ↦ Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [sub_eq_zero])
  rw [hroots, ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors hN0, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.2 hN (even_iff_two_dvd.2 hpN)
  have hap := intCast_ne_zero_of_isCoprime hpp hpN ha
  rw [← hroots, ← jacobiSym.legendreSym.to_jacobiSym]
  exact TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2
    (hpp.factorization_pos_of_dvd hN0 hpN).ne' hap

/-- **Square roots of a quadratic residue modulo an odd number** (Gauss, *Disquisitiones
Arithmeticae*, art. 333). For odd `N`, an integer `a` prime to `N` which is a square modulo `N` has
`2^ω(N)` square roots modulo `N`, where `ω(N)` is the number of distinct prime factors of `N`. -/
theorem natCard_sqrts_of_odd {N : ℕ} (hN : Odd N) {a : ℤ} (ha : IsCoprime a (N : ℤ))
    (h : IsSquare (a : ZMod N)) : Nat.card {x : ZMod N // x ^ 2 = a} = 2 ^ ω N := by
  have key := natCard_sqrts_eq_prod_jacobiSym_add_one hN ha
  rw [Finset.prod_congr rfl (g := fun _ ↦ (2 : ℤ)) fun p hp ↦ ?_, Finset.prod_const,
    ← cardDistinctFactors_eq_card_primeFactors] at key
  · exact_mod_cast key
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hap := intCast_ne_zero_of_isCoprime hpp hpN ha
  have hsq : IsSquare (a : ZMod p) := by simpa using h.map (ZMod.castHom hpN (ZMod p))
  rw [← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_one_iff p hap).2 hsq,
    one_add_one_eq_two]

/-- **Square roots of one modulo an odd number.** For odd `N`, there are `2^ω(N)` square roots of
one modulo `N`, where `ω(N)` is the number of distinct prime factors of `N`. This is the case
`a = 1` of `ZMod.natCard_sqrts_of_odd`. -/
theorem natCard_sq_eq_one_of_odd {N : ℕ} (hN : Odd N) :
    Nat.card {u : ZMod N // u ^ 2 = 1} = 2 ^ ω N := by
  have hsquare : IsSquare ((1 : ℤ) : ZMod N) := by
    exact ⟨1, by simp only [Int.cast_one, one_mul]⟩
  simpa only [Int.cast_one] using natCard_sqrts_of_odd hN (a := 1) isCoprime_one_left hsquare

/-- **Idempotents modulo an odd number.** For odd `N`, there are `2^ω(N)` idempotents in `ℤ/N`. -/
theorem natCard_isIdempotentElem_of_odd {N : ℕ} (hN : Odd N) :
    Nat.card {e : ZMod N // IsIdempotentElem e} = 2 ^ ω N := by
  rw [Nat.card_congr (IsIdempotentElem.equivSqEqOne _ (isUnit_two_of_odd hN)),
    natCard_sq_eq_one_of_odd hN]

end ZMod

namespace ArithmeticFunction

/-- `2^ω(n) = 2` exactly when `n` is a prime power. This reformulates Mathlib's
`ArithmeticFunction.cardDistinctFactors_eq_one_iff`. -/
theorem two_pow_cardDistinctFactors_eq_two_iff {n : ℕ} : 2 ^ ω n = 2 ↔ IsPrimePow n := by
  rw [← cardDistinctFactors_eq_one_iff]
  exact ⟨fun h ↦ Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm),
    fun h ↦ by rw [h, pow_one]⟩

end ArithmeticFunction
