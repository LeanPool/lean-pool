/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # Exact rational work bounds for the C200 one-site Gaussian routine
These lemmas model the paired alternating kernel of thermal_table.py,
not the bit instructions or memory behavior of CPython's Fraction class. -/

@[expose] public section

namespace C200.Coding.Resource

/-- The positive term updated by each division and multiplication in expneg. -/
def expTerm (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => expTerm x n * (x / ((n + 1 : ℕ) : ℚ))

/-- Each odd low and even high partial sum used by the paired Taylor loop. -/
def expPartial (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then expPartial x n - expTerm x (n + 1)
             else expPartial x n + expTerm x (n + 1)

/-- One common denominator protects both terms and partial sums from a
recursively multiplied sequence of unrelated rational denominators. -/
def commonDen (x : ℚ) (n : ℕ) : ℕ := x.den ^ n * n.factorial

theorem den_divNat (x : ℚ) (n : ℕ) (hn : 0 < n) :
    (x / (n : ℚ)).den ∣ x.den * n := by
  have hz : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa [div_eq_mul_inv, Rat.den_inv_of_ne_zero hz] using Rat.mul_den_dvd x ((n : ℚ)⁻¹)

theorem commonDen_succ (x : ℚ) (n : ℕ) :
    commonDen x (n + 1) = commonDen x n * (x.den * (n + 1)) := by
  simp [commonDen, pow_succ, Nat.factorial_succ]
  ac_rfl

/-- The exact rational term can always be stored with divisor denominator. -/
theorem term_den_dvd (x : ℚ) (n : ℕ) : (expTerm x n).den ∣ commonDen x n := by
  induction n with
  | zero => simp [expTerm, commonDen]
  | succ n ih =>
    rw [expTerm, commonDen_succ]
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ih (den_divNat x (n + 1) (by omega)))

/-- Exact arithmetic for the sum likewise uses one common denominator,
using divisibility of an LCM rather than multiplying denominators at each sum. -/
theorem partial_den_dvd (x : ℚ) (n : ℕ) : (expPartial x n).den ∣ commonDen x n := by
  induction n with
  | zero => simp [expPartial, commonDen]
  | succ n ih =>
    have ih' : (expPartial x n).den ∣ commonDen x (n + 1) := by
      rw [commonDen_succ]; exact ih.trans (dvd_mul_right _ _)
    have D := Nat.lcm_dvd ih' (term_den_dvd x (n + 1))
    rw [expPartial]
    split
    · exact (Rat.sub_den_dvd_lcm _ _).trans D
    · exact (Rat.add_den_dvd_lcm _ _).trans D

/-- Range reduction guarantees x≤1/2. Each tested term is then bounded
by 2^(-n); n! was not needed for this simple stopping upper bound. -/
theorem expTerm_small {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (n : ℕ) :
    0 ≤ expTerm x n ∧ expTerm x n ≤ (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => simp [expTerm]
  | succ n ih =>
    have hp : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    have hd : x / ((n + 1 : ℕ) : ℚ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp]
      have : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      linarith
    constructor
    · rw [expTerm]; positivity [ih.1]
    · rw [expTerm, pow_succ]
      exact mul_le_mul ih.2 hd (by positivity) (by positivity)

/-- The paired loop tests one even term after each two updates. It must meet
the integer-grid threshold by pair b, using no more than 2*b term updates. -/
theorem expTerm_pair_stops {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (b : ℕ) :
    expTerm x (2 * b) * (2 : ℚ) ^ b ≤ 1 := by
  calc
    _ ≤ (1 / 2 : ℚ) ^ (2 * b) * (2 : ℚ) ^ b := mul_le_mul_of_nonneg_right (expTerm_small hx hx'
      _).2 (by positivity)
    _ ≤ 1 := by
      have h : (1 / 2 : ℚ) ^ (2 * b) ≤ (1 / 2 : ℚ) ^ b :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
      rw [←mul_pow]
      norm_num

/-- The exact rational magnitude is at most linear in the number of updates.
This controls the numerator as well as denominator, using a loose bound. -/
theorem expPartial_abs_le {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (n : ℕ) :
    |expPartial x n| ≤ (n : ℚ) + 1 := by
  induction n with
  | zero => norm_num [expPartial]
  | succ n ih =>
    have ht := expTerm_small hx hx' (n + 1)
    have H : |expTerm x (n + 1)| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    rw [expPartial]
    push_cast
    split
    · have A := abs_add_le (expPartial x n) (-expTerm x (n + 1))
      rw [← sub_eq_add_neg, abs_neg] at A
      linarith
    · have A := abs_add_le (expPartial x n) (expTerm x (n + 1))
      linarith

/-- If the input denominator fits b bits up to endpoint and n≤2^L,
a reduced exact Taylor denominator is bounded by 2^[n (b+L)]. -/
theorem commonDen_bound {x : ℚ} {n b L : ℕ}
    (hx : x.den ≤ 2 ^ b) (hn : n ≤ 2 ^ L) :
    commonDen x n ≤ 2 ^ (n * (b + L)) := by
  calc
    _ ≤ x.den ^ n * n ^ n := Nat.mul_le_mul_left _ (Nat.factorial_le_pow n)
    _ ≤ (2 ^ b) ^ n * (2 ^ L) ^ n := Nat.mul_le_mul (Nat.pow_le_pow_left hx _)
      (Nat.pow_le_pow_left hn _)
    _ = _ := by rw [←mul_pow, ←pow_add, ←pow_mul, Nat.mul_comm (b + L)]


/-- Original positive-denominator representation: bound the numerator
of a rational whose magnitude is already bounded. -/
theorem rat_num_bound {q : ℚ} {n : ℕ} (hq : |q| ≤ (n : ℚ)) :
    q.num.natAbs ≤ n * q.den := by
  have hD : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  rw [← q.num_div_den] at hq
  have hbounds := abs_le.mp hq
  have hlow : -(n : ℚ) * (q.den : ℚ) ≤ q.num :=
    (le_div_iff₀ hD).mp hbounds.1
  have hupp : (q.num : ℚ) ≤ (n : ℚ) * (q.den : ℚ) :=
    (div_le_iff₀ hD).mp hbounds.2
  have habs : |(q.num : ℚ)| ≤ (n : ℚ) * (q.den : ℚ) := by
    apply abs_le.mpr
    constructor <;> linarith
  exact_mod_cast (show (q.num.natAbs : ℤ) ≤ ((n * q.den : ℕ) : ℤ) from by
    rw [Int.natCast_natAbs]
    exact_mod_cast habs)

/-- Both retained integers in the exact Taylor loop have polynomial bit
length: at most 1+n(b+L) bits for the denominator, and 2+L+n(b+L)
magnitude bits for numerator. The displayed inequalities use powers of two
directly and include zero and power-of-two endpoints. -/
theorem expPartial_storage_bound {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {n b L : ℕ}
    (hx : x.den ≤ 2 ^ b) (hn : n ≤ 2 ^ L) :
    (expPartial x n).den ≤ 2 ^ (n * (b + L)) ∧
    (expPartial x n).num.natAbs ≤ 2 ^ (n * (b + L) + (L + 1)) := by
  have hd := (Nat.le_of_dvd (show 0 < commonDen x n by unfold commonDen; positivity)
    (partial_den_dvd x n)).trans (commonDen_bound hx hn)
  refine ⟨hd, ?_⟩
  have hn' : n + 1 ≤ 2 ^ (L + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ L := by positivity
    omega
  calc
    _ ≤ (n + 1) * (expPartial x n).den :=
      rat_num_bound (by simpa only [Nat.cast_add, Nat.cast_one] using expPartial_abs_le hx0 hx1 n)
    _ ≤ 2 ^ (L + 1) * 2 ^ (n * (b + L)) := Nat.mul_le_mul hn' hd
    _ = _ := by rw [Nat.mul_comm, ←pow_add]

/-- Each normalized (magnitude numerator, denominator) pair for a Taylor
term is at most as large as the corresponding common denominator. -/
theorem expTerm_storage_bound {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) {n b L : ℕ}
    (hx : x.den ≤ 2 ^ b) (hn : n ≤ 2 ^ L) :
    (expTerm x n).den ≤ 2 ^ (n * (b + L)) ∧
    (expTerm x n).num.natAbs ≤ 2 ^ (n * (b + L)) := by
  have hd := (Nat.le_of_dvd (show 0 < commonDen x n by unfold commonDen; positivity)
    (term_den_dvd x n)).trans (commonDen_bound hx hn)
  have h := expTerm_small hx0 hx1 n
  have mag : |expTerm x n| ≤ ((1 : ℕ) : ℚ) := by
    rw [abs_of_nonneg h.1]
    exact h.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact ⟨hd, (show _ ≤ (expTerm x n).den by simpa using rat_num_bound mag).trans hd⟩

/-- Each directed rounding is the literal integer operation used in expneg. -/
def squareLow (S a : ℕ) : ℕ := (a * a) / S
/-- For a positive grid scale `S`, round the scaled square `b * b / S` upward and cap it at `S`. -/
def squareUp (S b : ℕ) : ℕ := min S ((b * b + S - 1) / S)

/-- Squaring a rounded endpoint immediately returns to the same fixed grid.
The largest pre-division numerator is at most S²+S, not S^(2^r). -/
theorem square_fixed_storage {S a b : ℕ} (ha : a ≤ S) (hb : b ≤ S) :
    squareLow S a ≤ S ∧ squareUp S b ≤ S ∧ a * a ≤ S * S ∧ b * b + S - 1 ≤ S * S + S := by
  have M := Nat.mul_le_mul ha ha
  have N := Nat.mul_le_mul hb hb
  exact ⟨Nat.div_le_of_le_mul M, min_le_left _ _, M, by omega⟩

/-- Repeated directed squarings always keep both endpoints on the same grid. -/
theorem iter_square_fixed_storage {S a b : ℕ} (ha : a ≤ S) (hb : b ≤ S) (k : ℕ) :
    (squareLow S)^[k] a ≤ S ∧ (squareUp S)^[k] b ≤ S := by
  induction k with
  | zero => exact ⟨ha, hb⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have HH := square_fixed_storage ih.1 ih.2
    exact ⟨HH.1, HH.2.1⟩

end C200.Coding.Resource
