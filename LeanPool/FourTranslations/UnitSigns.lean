/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

/-
Adapted from version 1.1.0 of * A four - piece lower bound for dissections between noncongruent
regular polygons*, https://github.com / kanicoro0 / regular - polygon - dissection / tree/
757b4a18eea87584707afe09edc34cd3d36325cd, under Apache 2.0. The upstream port isolates the
cyclotomic sign argument and transports a square under the two embeddings.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The upper and lower halves of a reduced residue system

Two moduli can be compared through their gcd. Only representatives
of the classes of 1 and 3 in the common divisor will be needed.
-/
@[expose] public section

namespace FourTranslations
namespace UnitSigns
variable {m n a b d D p s : ℕ}

/-- The residue of `a` lies strictly below half of the modulus. -/
def Upper (n a : ℕ) := 2 * (a % n) < n

/-- Coprime lifts whose residues at both moduli have the same half-interval test. -/
def Agree (m n : ℕ) := ∀ a b : ℕ, a.Coprime m → b.Coprime n →
  a ≡ b [MOD m.gcd n] → (Upper m a ↔ Upper n b)

theorem upper_of_lt (lt : 2 * a < n) : Upper n a := by
  classical
  rwa [Upper, Nat.mod_eq_of_lt (show a < n by omega)]

theorem not_upper (lt : a < n) (le : n ≤ 2 * a) : ¬Upper n a := by
  classical
  rw [Upper, Nat.mod_eq_of_lt lt]
  omega

theorem upper_one (h : 3 ≤ m) : Upper m 1 := upper_of_lt (by omega)

theorem upper_invariant (h : a ≡ b [MOD n]) : Upper n a ↔ Upper n b := by
  classical
  unfold Upper
  rw [show a % n = b % n from h]

theorem coprime_of_mod (h : a ≡ b [MOD n]) (hb : b.Coprime n) : a.Coprime n :=
  h.gcd_eq.trans hb

/-- Lift to an odd representative so that the fourth root of unity
is in the same cyclotomic field. -/
theorem odd_lift (h : a.Coprime n) :
    ∃ s, s.Coprime (4 * n) ∧ s ≡ a [MOD n] := by
  classical
  have choose (x : ℕ) (odd : ¬ 2 ∣ x) (e : x ≡ a [MOD n]) :
      x.Coprime (4 * n) ∧ x ≡ a [MOD n] := by
    have two := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm
    exact ⟨(two.pow_right 2).mul_right (coprime_of_mod e h), e⟩
  by_cases even : 2 ∣ a
  · have odd : ¬2 ∣ n := fun t => by
      have u := Nat.dvd_gcd even t
      rw [show a.gcd n = 1 from h] at u
      omega
    exact ⟨a + n, choose _ (by omega) (by simp [Nat.ModEq])⟩
  exact ⟨a, choose _ even .rfl⟩

theorem witness (h : ¬ Agree m n) :
    ∃ s, s.Coprime (4 * (m * n)) ∧ ¬(Upper m s ↔ Upper n s) := by
  classical
  unfold Agree at h
  push Not at h
  obtain ⟨a, b, ha, hb, e, ne⟩ := h
  obtain ⟨k, hk, lk⟩ := Nat.chineseRemainder' e
  obtain ⟨s, u, t⟩ := odd_lift ((coprime_of_mod hk ha).mul_right (coprime_of_mod lk hb))
  have p := upper_invariant ((t.of_dvd (Nat.dvd_mul_right m n)).trans hk)
  have q := upper_invariant ((t.of_dvd (Nat.dvd_mul_left n m)).trans lk)
  exact ⟨s, u, fun g => by
    have t' := p.symm.trans (g.trans q)
    tauto⟩

theorem Agree.factor (h : Agree m n) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    3 ≤ m.gcd n := by
  classical
  have neg : ¬Upper n (n - 1) := not_upper (by omega) (by omega)
  have c : (n - 1).Coprime n :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ n)).mpr (Nat.coprime_one_left _)
  have e : ¬ 1 ≡ n - 1 [MOD m.gcd n] :=
    fun t => neg ((h 1 _ (Nat.coprime_one_left _) c t).mp (upper_one hm))
  have z := Nat.gcd_pos_of_pos_left n (by omega : 0 < m)
  have dvd := Nat.gcd_dvd_right m n
  by_contra! small
  apply e
  rw [Nat.modEq_iff_dvd' (by omega)]
  have hd : m.gcd n ∣ 2 := by
    rcases (by omega : m.gcd n = 1 ∨ m.gcd n = 2) with a | a <;> rw [a]
    decide
  rw [Nat.sub_sub]
  exact Nat.dvd_sub dvd hd

theorem reduced_not_zero (hn : 3 ≤ n) (h : s.Coprime n) :
    0 < s % n ∧ 2 * (s % n) ≠ n := by
  classical
  have co : (s % n).Coprime n := coprime_of_mod (by simp [Nat.ModEq]) h
  constructor
  · by_contra! le
    rw [Nat.eq_zero_of_le_zero le] at co
    have := co.gcd_eq_one
    rw [Nat.gcd_zero_left] at this
    omega
  intro e
  have dvd : s % n ∣ n := ⟨2, by rw [mul_comm]; exact e.symm⟩
  have one := Nat.dvd_gcd (dvd_refl _) dvd
  rw [co.gcd_eq_one] at one
  have := Nat.eq_one_of_dvd_one one
  omega

end UnitSigns
end FourTranslations
