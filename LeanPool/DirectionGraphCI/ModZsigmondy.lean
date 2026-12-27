/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy

/-!
# Primitive prime divisors for direction graphs

Tau Ceti supplies the Bang–Zsigmondy theorem for differences of coprime powers.
This module records its base-one forms and the order facts used in the Sylow argument.
-/

@[expose] public section

namespace MPY2612Sec1.Zsigmondy

theorem dvd_pow_sub_one_iff_orderOf_zmod_dvd {ℓ a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    ℓ ∣ a ^ n - 1 ↔ orderOf (a : ZMod ℓ) ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow n a ha), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

theorem orderOf_zmod_dvd_sub_one {ℓ a : ℕ} [Fact ℓ.Prime] (ha : ¬ ℓ ∣ a) :
    orderOf (a : ZMod ℓ) ∣ ℓ - 1 :=
  ZMod.orderOf_dvd_card_sub_one (mt (ZMod.natCast_eq_zero_iff a ℓ).mp ha)

theorem not_dvd_of_dvd_pow_sub_one {ℓ n a : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (ha : 1 ≤ a) (hdiv : ℓ ∣ a ^ n - 1) : ¬ ℓ ∣ a := fun hℓa => by
  have h2 : ℓ ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub (dvd_pow hℓa hn.ne') hdiv
  rw [Nat.sub_sub_self (Nat.one_le_pow n a ha)] at h2; exact hℓ.not_dvd_one h2

/-- `IsZsigmondyPrime a n p`: `1 ≤ a`, `0 < n`, `p` prime, `p ∣ a ^ n - 1`, and
`∀ k, 0 < k → k < n → ¬ p ∣ a ^ k - 1`. -/
def IsZsigmondyPrime (a n p : ℕ) : Prop :=
  1 ≤ a ∧ 0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ a ^ k - 1

theorem isZsigmondyPrime_two_two_three : IsZsigmondyPrime 2 2 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro k hk0 hk2
  have hk1 : k = 1 := by omega
  subst hk1
  decide

namespace IsZsigmondyPrime
variable {a n p : ℕ}

theorem one_le (h : IsZsigmondyPrime a n p) : 1 ≤ a := h.1
theorem pos (h : IsZsigmondyPrime a n p) : 0 < n := h.2.1
theorem prime (h : IsZsigmondyPrime a n p) : p.Prime := h.2.2.1
theorem dvd (h : IsZsigmondyPrime a n p) : p ∣ a ^ n - 1 := h.2.2.2.1
theorem not_dvd_of_lt {k : ℕ} (h : IsZsigmondyPrime a n p) (hk0 : 0 < k) (hkn : k < n) :
    ¬ p ∣ a ^ k - 1 := h.2.2.2.2 k hk0 hkn

theorem not_dvd_base (h : IsZsigmondyPrime a n p) : ¬ p ∣ a :=
  not_dvd_of_dvd_pow_sub_one h.prime h.pos h.one_le h.dvd

end IsZsigmondyPrime

theorem isZsigmondyPrime_iff_orderOf_eq_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ orderOf (a : ZMod p) = n := by
  have hiff : ∀ k : ℕ, p ∣ a ^ k - 1 ↔ (a : ZMod p) ^ k = 1 := fun k => by
    rw [dvd_pow_sub_one_iff_orderOf_zmod_dvd ha, orderOf_dvd_iff_pow_eq_one]
  rw [IsZsigmondyPrime, orderOf_eq_iff hn]
  exact ⟨fun ⟨_, _, _, hdvd, hnot⟩ =>
      ⟨(hiff n).mp hdvd, fun k hkn hk0 => mt (hiff k).mpr (hnot k hk0 hkn)⟩,
    fun ⟨hpow, hnot⟩ =>
      ⟨ha, hn, hp, (hiff n).mpr hpow, fun k hk0 hkn => mt (hiff k).mp (hnot k hkn hk0)⟩⟩

theorem isZsigmondyPrime_iff_isPrimitiveRoot_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ IsPrimitiveRoot (a : ZMod p) n := by
  rw [isZsigmondyPrime_iff_orderOf_eq_of_pos ha hn hp, IsPrimitiveRoot.iff_orderOf]

namespace IsZsigmondyPrime
variable {a n p : ℕ}

theorem orderOf_eq (h : IsZsigmondyPrime a n p) : orderOf (a : ZMod p) = n :=
  (isZsigmondyPrime_iff_orderOf_eq_of_pos h.one_le h.pos h.prime).mp h

theorem dvd_sub_one (h : IsZsigmondyPrime a n p) : n ∣ p - 1 := by
  have : Fact p.Prime := ⟨h.prime⟩
  rw [← h.orderOf_eq]
  exact orderOf_zmod_dvd_sub_one h.not_dvd_base

theorem lt_prime (h : IsZsigmondyPrime a n p) : n < p := by
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h.prime.one_lt) h.dvd_sub_one
  have hp2 := h.prime.two_le
  omega

theorem two_lt_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : 2 < p :=
  lt_of_le_of_lt hn h.lt_prime

theorem ne_two_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : p ≠ 2 :=
  (h.two_lt_of_two_le hn).ne'

theorem two_le_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : 2 ≤ m := by
  by_contra! hm; have hpos := h.pos; obtain rfl : m = 1 := by omega
  exact h.prime.not_dvd_one h.dvd

theorem ne_two_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : p ≠ 2 :=
  h.ne_two_of_two_le h.two_le_of_two

end IsZsigmondyPrime

/-- The base-two primitive divisor theorem for exponents at least two other than six. -/
theorem exists_isZsigmondyPrime_two {m : ℕ} (hm : 2 ≤ m) (hne : m ≠ 6) :
    ∃ p : ℕ, IsZsigmondyPrime 2 m p := by
  obtain ⟨p, hp, horder⟩ := TauCeti.exists_prime_orderOf_two_eq hm hne
  exact ⟨p, (isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide) (by omega) hp).mpr horder⟩

/-- The primitive divisor theorem for base and exponent at least three. -/
theorem exists_isZsigmondyPrime_of_three_le {a n : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n) :
    ∃ p : ℕ, IsZsigmondyPrime a n p := by
  obtain ⟨p, hp, horder⟩ := TauCeti.exists_prime_orderOf_eq ha hn
  exact ⟨p, (isZsigmondyPrime_iff_orderOf_eq_of_pos (by omega) (by omega) hp).mpr horder⟩

/-- For `a ≥ 2` and `d ≥ 3` with `(a, d) ≠ (2, 6)`, `a ^ d - 1` has a primitive prime divisor. -/
theorem exists_zsigmondy_prime_of_ge_three {a d : ℕ} (ha : 2 ≤ a) (hd : 3 ≤ d)
    (hne : ¬ (a = 2 ∧ d = 6)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ^ d - 1 ∧ ∀ k : ℕ, 0 < k → k < d → ¬ r ∣ a ^ k - 1 := by
  simpa only [one_pow] using
    TauCeti.exists_prime_dvd_pow_sub_pow (a := a) (b := 1) (n := d)
      Nat.one_pos (by omega) (Nat.coprime_one_right a) (by omega)
      (fun hd2 => by omega) (fun hd6 => Or.inl (fun ha2 => hne ⟨ha2, hd6⟩))

end MPY2612Sec1.Zsigmondy
