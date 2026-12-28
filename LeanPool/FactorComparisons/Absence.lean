/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Marker

/-!
# Intervals avoiding a periodic marker

Equality of two blocks in the characteristic word of the multiples of p.
-/

@[expose] public section

namespace FactorBound.PowerTests

/-- Characteristic word of multiples of p, indexed from zero. -/
def mark (p a : ℕ) : Bool := decide (p ∣ a)

/-- No marker occurs in the half-open interval of n positions beginning at a. -/
def avoids (p a n : ℕ) : Prop := ∀ i < n, ¬ p ∣ a+i

lemma equality (p a b n : ℕ) :
    (∀ i < n, mark p (a + i) = mark p (b + i)) ↔
      a % p = b % p ∨ (avoids p a n ∧ avoids p b n) := by
  have iff {x y} : mark p x = mark p y ↔ (p ∣ x ↔ p ∣ y) := by
    simp only [mark, decide_eq_decide]
  constructor
  · intro h
    by_cases e : a % p = b % p
    · exact Or.inl e
    have q (i : ℕ) (hi : i < n) := iff.mp (h i hi)
    have fail (i) (hi : i < n) (u : p ∣ a+i) : False := by
      have ha := Nat.modEq_zero_iff_dvd.mpr u
      have hb := Nat.modEq_zero_iff_dvd.mpr ((q i hi).mp u)
      exact e (Nat.ModEq.add_right_cancel' i (ha.trans hb.symm))
    exact Or.inr ⟨fail, fun i hi v => fail i hi ((q i hi).mpr v)⟩
  · rintro (h|⟨u, v⟩) i hi
    · exact iff.mpr (((show a ≡ b [MOD p] from h).add_right i).dvd_iff (dvd_refl p))
    · exact iff.mpr (iff_of_false (u i hi) (v i hi))

lemma avoids_iff {p a n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    avoids p a n ↔ a % p ≠ 0 ∧ a % p + n ≤ p := by
  have small := Nat.mod_lt a hp
  constructor
  · intro h
    constructor
    · intro he
      exact h 0 hn (by rw [Nat.add_zero, Nat.dvd_iff_mod_eq_zero]; exact he)
    · by_contra hbig
      apply h (p-a%p) (by omega)
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.add_sub_of_le small.le, Nat.mod_self]
  · rintro ⟨nz, le⟩ i hi hd
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)] at hd
    omega

lemma reduce {Q L x : ℕ} (hQ : 1 < Q) (hL : 0 < L) (hx : x ≤ 1) (a : ℕ) :
    (Q * a + x) % (Q * L) = Q * (a % L) + x := by
  have e := Nat.mul_le_mul_left Q (Nat.mod_lt a hL)
  rw [Nat.mul_succ] at e
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]

lemma aligned {Q L x y : ℕ} (hQ : 1 < Q) (hL : 0 < L)
    (hx : x ≤ 1) (hy : y ≤ 1) (a b : ℕ) :
    (Q * a + x) % (Q * L) = (Q * b + y) % (Q * L) ↔ (x = y ∧ a % L = b % L) := by
  rw [reduce hQ hL hx, reduce hQ hL hy]
  constructor
  · intro e
    have eq := congrArg (· % Q) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show x < Q by omega),
      Nat.mod_eq_of_lt (show y < Q by omega)] at eq
    subst y
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_right_cancel e)⟩
  · rintro ⟨rfl, h⟩
    rw [h]

lemma skips {Q L x n : ℕ} (hQ : 1 < Q) (hL : 0 < L) (hx : x ≤ 1)
    (hn : 0 < n) (a : ℕ) :
    avoids (Q * L) (Q * a + x) (Q * n) ↔ clear L a n x := by
  have q : 0 < Q := by omega
  rw [avoids_iff (Nat.mul_pos q hL) (Nat.mul_pos q hn), reduce hQ hL hx]
  rw [Nat.add_right_comm _ x, ← Nat.mul_add]
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
  · have scale : Q * (a % L + n) ≤ Q * L ↔ a % L + n ≤ L :=
      not_lt.symm.trans ((not_congr (Nat.mul_lt_mul_left q)).trans not_lt)
    simp [clear, Nat.ne_of_gt q, scale]
  · simp [clear, Nat.mul_lt_mul_left q]

theorem read_test {Q L x y n : ℕ} (hQ : 1 < Q) (hL : 0 < L) (hx : x ≤ 1)
    (hy : y ≤ 1) (hn : 0 < n) (a b : ℕ) :
    (∀ i < Q * n, mark (Q * L) (Q * a + x + i) = mark (Q * L) (Q * b + y + i)) ↔
      acceptsAt L a b n x y := by
  rw [equality, aligned hQ hL hx hy, skips hQ hL hx hn, skips hQ hL hy hn]
  rfl

end FactorBound.PowerTests
