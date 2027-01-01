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

public import LeanPool.FourTranslations.UnitSigns

/-! # Classifying pairs with identical half - system signs

Suppose that n = pD and that gcd(m, n) divides D. Among the last
two representatives 1 + iD we can lose at most one to the prime p.
When p = 3 a second test uses the two representatives of 3 which
are units. This avoids any general surjectivity lemma for units.
-/
@[expose] public section

namespace FourTranslations
namespace UnitSigns
variable {m n a b d D p s : ℕ}

theorem same_residue (a i D : ℕ) : a ≡ a + i * D [MOD D] := by
  classical
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_left _ _

theorem Agree.lasts {i} (h : Agree m (p * D)) (hm : 3 ≤ m)
    (hp : p.Prime) (hd : m.gcd (p * D) ∣ D)
    (lo : p * D ≤ 2 * (1 + i * D)) (hi : 1 + i * D < p * D) : p ∣ 1 + i * D := by
  classical
  by_contra not_dvd
  have co := (Nat.coprime_add_mul_right_left 1 D i).mpr (Nat.coprime_one_left D)
  have u := ((hp.coprime_iff_not_dvd.mpr not_dvd).symm.mul_right co)
  exact not_upper hi lo ((h _ _ (Nat.coprime_one_left _) u
    ((same_residue 1 i D).of_dvd hd)).mp (upper_one hm))

theorem Agree.first_prime (h : Agree m (p * D)) (hm : 3 ≤ m)
    (hp : p.Prime) (hd : m.gcd (p * D) ∣ D) (large : 3 ≤ D) :
    p ≤ 3 ∧ p ∣ 1 + (p - 1) * D := by
  classical
  have le := hp.two_le
  have e : p * D = (p - 1) * D + D := by
    calc
      _ = (p - 1 + 1) * D := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [add_mul, one_mul]
  have g : D ≤ (p - 1) * D := by
    simpa only [one_mul] using Nat.mul_le_mul_right D (by omega : 1 ≤ p - 1)
  have last := h.lasts (i := p - 1) hm hp hd (by omega) (by omega)
  refine ⟨?_, last⟩
  by_contra! big
  have eq : p * D = (p - 2) * D + 2 * D := by
    calc
      _ = (p - 2 + 2) * D := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [add_mul]
  have bound := Nat.mul_le_mul_right D (by omega : 2 ≤ p - 2)
  have prev := h.lasts (i := p - 2) hm hp hd (by omega) (by omega)
  have div := Nat.dvd_sub last prev
  rw [show (1 + (p - 1) * D) - (1 + (p - 2) * D) = D by omega] at div
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right div _)).mp last))

theorem Agree.three (h : Agree m (3 * D)) (hm : 3 ≤ m)
    (hd : m.gcd (3 * D) ∣ D) (large : 3 ≤ D) : D = 4 := by
  classical
  have last : 3 ∣ 1 + 2 * D := (h.first_prime hm Nat.prime_three hd large).2
  have copD := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ D by omega)
  have copM := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ m from fun e =>
    Nat.prime_three.coprime_iff_not_dvd.mp copD
      (dvd_trans (Nat.dvd_gcd e (Nat.dvd_mul_right 3 D)) hd))
  by_contra ne
  have large' : 6 < D := by omega
  have unit (i : ℕ) (hi : i = 1 ∨ i = 2) : (3 + i * D).Coprime (3 * D) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by
        rcases hi with rfl | rfl <;> omega)).symm
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr copD
  have pos := (h _ _ copM (unit 1 (.inl rfl)) ((same_residue 3 1 D).of_dvd hd)).mpr
    (upper_of_lt (by omega))
  exact not_upper (by omega : 3 + 2 * D < 3 * D) (by omega)
    ((h _ _ copM (unit 2 (.inr rfl)) ((same_residue 3 2 D).of_dvd hd)).mp pos)

theorem Agree.factor_prime {q} (h : Agree m n) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (fac : n = q * (m.gcd n)) (hp : p.Prime) (div : p ∣ q) :
    (n = 12 ∧ m.gcd n ∣ 4) ∨ (p = 2 ∧ ¬4 ∣ n) := by
  classical
  obtain ⟨t, ht⟩ := div
  let D := t * (m.gcd n)
  have e : n = p * D := by rw [ht, mul_assoc] at fac; exact fac
  have hd : m.gcd (p * D) ∣ D := by rw [← e]; exact Nat.dvd_mul_left _ _
  have nz : 0 < D := Nat.pos_of_ne_zero (fun z => by rw [z, mul_zero] at e; omega)
  have large : 3 ≤ D := (h.factor hm hn).trans (Nat.le_of_dvd nz (by rwa [← e] at hd))
  have H : Agree m (p * D) := by rwa [← e]
  obtain ⟨le, last⟩ := H.first_prime hm hp hd large
  have l := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
  · exact .inr ⟨rfl, by omega⟩
  have a := H.three hm hd large
  rw [← e, a] at hd
  exact .inl ⟨by rw [e, a], hd⟩

theorem Agree.twice (h : Agree m n) (hm : 3 ≤ m) (lt : m < n) (ne : ¬(n = 12 ∧ m.gcd n ∣ 4)) :
    n = 2 * m ∧ ¬ 2 ∣ m := by
  classical
  have hn : 3 ≤ n := by omega
  have dm := Nat.gcd_dvd_left m n
  have lo := Nat.le_of_dvd (by omega : 0 < m) dm
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right m n
  rw [mul_comm] at hq
  have only (p : ℕ) (prime : p.Prime) (pd : p ∣ q) :=
    (h.factor_prime hm hn hq prime pd).resolve_left ne
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd (n := q) (by
    intro one
    rw [one, one_mul] at hq
    omega)
  obtain ⟨rfl, four⟩ := only p hp pd
  obtain ⟨r, er⟩ := pd
  have r1 : r = 1 := by
    by_contra n1
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd n1
    have div : p ∣ q := by rw [er]; exact dvd_mul_of_dvd_right d _
    obtain ⟨rfl, _⟩ := only p hp div
    obtain ⟨u, hu⟩ := d
    apply four
    refine ⟨u * (m.gcd n), ?_⟩
    rw [er, hu] at hq
    exact hq.trans (by rw [← Nat.mul_assoc 2 2 u, Nat.mul_assoc])
  rw [r1, mul_one] at er
  rw [er] at hq
  have eq : m.gcd n = m := by
    obtain ⟨u, hu⟩ := dm
    have upper : u < 2 := by
      apply Nat.lt_of_mul_lt_mul_left
      exact (hu.symm.trans_lt (lt.trans_eq hq)).trans_eq (mul_comm _ _)
    have one : u = 1 := by
      rcases (by omega : u = 0 ∨ u = 1) with rfl | e
      · rw [mul_zero] at hu; omega
      exact e
    rw [one, mul_one] at hu
    exact hu.symm
  rw [eq] at hq
  omega

/-- The test in the common divisor leaves exactly two candidates.
For the doubled odd order the unit m + 2 distinguishes m from 2m
as soon as 2 is below the midpoint of m. -/
theorem Agree.exceptions (h : Agree m n) (hm : 3 ≤ m) (lt : m < n) :
    (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) := by
  classical
  by_cases tw : n = 12 ∧ m.gcd n ∣ 4
  · obtain ⟨rfl, d⟩ := tw
    have g := h.factor hm (by decide)
    have t := Nat.le_of_dvd (by decide : 0 < 4) d
    have e : m.gcd 12 = 4 := by
      by_contra z
      have y : m.gcd 12 = 3 := by omega
      rw [y] at d
      exact (by decide : ¬3 ∣ 4) d
    have v := Nat.gcd_dvd_left m 12
    rw [e] at v
    rcases (by omega : m = 4 ∨ m = 8) with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    have cmp := h 5 1 (by decide) (by decide) (by decide)
    exact (show ¬(Upper 8 5 ↔ Upper 12 1) by unfold Upper; decide) cmp |>.elim
  obtain ⟨rfl, odd⟩ := h.twice hm lt tw
  by_cases three : m = 3
  · exact .inl ⟨three, by rw [three]⟩
  have cop2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have unit : (2 + m).Coprime (2 * m) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ 2 + m by omega)).symm.mul_right
      (Nat.coprime_add_self_left.mpr cop2))
  have same : 2 ≡ 2 + m [MOD m.gcd (2 * m)] :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) (by simp [Nat.ModEq])
  exact (not_upper (by omega : 2 + m < 2 * m) (by omega)
    ((h 2 (2 + m) cop2 unit same).mp (upper_of_lt (by omega)))).elim

theorem classification (hm : 3 ≤ m) (lt : m < n) :
    (m = 3 ∧ n = 6) ∨ (m = 4 ∧ n = 12) ∨
    ∃ s, s.Coprime (4 * (m * n)) ∧ ¬(Upper m s ↔ Upper n s) := by
  classical
  by_cases same : Agree m n
  · exact (same.exceptions hm lt).elim Or.inl (fun h => .inr (.inl h))
  exact .inr (.inr (witness same))

end UnitSigns
end FourTranslations
