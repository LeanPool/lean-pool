/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Absence

/-!
# Testing marker avoidance below saturation

At an unsaturated scale, apart from alignment we need only a common feasibility threshold and
three divisibility tests per track.
-/

@[expose] public section

namespace FactorBound.PowerTests

/-- The current block contains the interval up to its right endpoint. -/
def fits (L a n : ℕ) : Prop := a%L+n ≤ L

variable {Q L a b n m x y z : ℕ}

lemma scaled (_hq : 0 < Q) (hl : 0 < L) (hx : x < Q) (a : ℕ) :
    (Q * a + x) % (Q * L) = Q * (a % L) + x := by
  have e := Nat.mul_le_mul_left Q (Nat.mod_lt a hl)
  rw [Nat.mul_succ] at e
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]

lemma coincide (hq : 0 < Q) (hl : 0 < L) (hx : x < Q) (hy : y < Q) :
    (Q * a + x) % (Q * L) = (Q * b + y) % (Q * L) ↔ (x = y ∧ a % L = b % L) := by
  rw [scaled hq hl hx, scaled hq hl hy]
  constructor
  · intro e
    have eq := congrArg (· % Q) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at eq
    subst y
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel e)⟩
  · rintro ⟨rfl, h⟩
    rw [h]

lemma feasible (hq : 0 < Q) (hl : 0 < L) (hx : x < Q)
    (h : avoids (Q * L) (Q * a + x) (Q * n + z)) : fits L a n := by
  by_cases hn : n = 0
  · exact hn.symm ▸ (show fits L a 0 from (Nat.mod_lt _ hl).le)
  have len : 0 < Q*n+z := Nat.add_pos_left (Nat.mul_pos hq (Nat.pos_of_ne_zero hn)) _
  have bound := ((avoids_iff (Nat.mul_pos hq hl) len).mp h).2
  rw [scaled hq hl hx] at bound
  change a%L+n ≤ L
  by_contra! bad
  have c := (Nat.mul_lt_mul_left hq).mpr bad
  rw [Nat.mul_add] at c
  omega

lemma end_div (hl : 2 ≤ L) (u : ℕ) (hu : u ≤ L + 1) :
    L ∣ u ↔ u = 0 ∨ u = L := by
  constructor
  · intro e
    by_cases h : u ≤ L
    · by_cases z : u = 0
      · exact Or.inl z
      have := Nat.le_of_dvd (by omega : 0 < u) e
      exact Or.inr (by omega)
    rw [show u = L+1 by omega, Nat.dvd_add_right (dvd_refl L)] at e
    have := Nat.le_of_dvd (by decide : 0 < 1) e
    omega
  · rintro (rfl|rfl) <;> simp

lemma at_end (hl : 2 ≤ L) (hf : fits L a n) :
    (L ∣ a + n ↔ (a % L = 0 ∧ n = 0) ∨ a % L + n = L) ∧
    (L ∣ a + n + 1 ↔ a % L + n + 1 = L) := by
  have h : a ≡ a%L [MOD L] := (Nat.mod_mod _ _).symm
  unfold fits at hf
  rw [(h.add_right n).dvd_iff (dvd_refl _),
      ((h.add_right n).add_right 1).dvd_iff (dvd_refl _),
      end_div hl _ (by omega), end_div hl _ (by omega)]
  omega

lemma length_test (hx : x < Q) (hz : z < Q) (hu : a ≤ L) :
    Q * a + (x + z) ≤ Q * L ↔
    (a = L → x + z = 0) ∧ (a + 1 = L → x + z ≤ Q) := by
  by_cases e : a = L
  · subst L
    omega
  by_cases d : a+1 = L
  · rw [←d, Nat.mul_succ]
    omega
  have t := Nat.mul_le_mul_left Q (show a+2 ≤ L by omega)
  rw [Nat.mul_add, Nat.mul_two] at t
  omega

lemma window (hl : 2 ≤ L) (hx : x < Q) (hz : z < Q) (ha : fits L a n)
    (hb : fits L b m) (empty : n = 0 ↔ m = 0)
    (h : (L ∣ a ↔ L ∣ b) ∧ (L ∣ a + n ↔ L ∣ b + m) ∧ (L ∣ a + n + 1 ↔ L ∣ b + m + 1)) :
    avoids (Q * L) (Q * a + x) (Q * n + z) ↔ avoids (Q * L) (Q * b + x) (Q * m + z) := by
  have hq : 0 < Q := by omega
  have lo : 0 < L := by omega
  by_cases zero : n = 0 ∧ z = 0
  · simp [zero.1, empty.mp zero.1, zero.2, avoids]
  have pos (v : ℕ) (hv : ¬(v = 0 ∧ z = 0)) : 0 < Q*v+z := by
    by_cases zz : v = 0
    · omega
    exact Nat.add_pos_left (Nat.mul_pos hq (Nat.pos_of_ne_zero zz)) _
  have h1 := (at_end hl ha)
  have h2 := (at_end hl hb)
  have start : a%L = 0 ↔ b%L = 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using h.1
  have right : a%L+n = L ↔ b%L+m = L := by
    have d := (h1.1.symm.trans h.2.1).trans h2.1
    omega
  have near := (h1.2.symm.trans h.2.2).trans h2.2
  rw [avoids_iff (Nat.mul_pos hq lo) (pos n zero),
      avoids_iff (Nat.mul_pos hq lo) (pos m (by omega)), scaled hq lo hx, scaled hq lo hx]
  have combine (i j : ℕ) : Q*i+x+(Q*j+z) = Q*(i+j)+(x+z) := by rw [Nat.mul_add]; omega
  rw [combine, combine, length_test hx hz ha, length_test hx hz hb, right, near]
  simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt hq, false_or, start]

end FactorBound.PowerTests
