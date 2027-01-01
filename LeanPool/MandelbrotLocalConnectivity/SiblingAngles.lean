/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # The angles of the sibling, [Jas26b, Proposition 14.1]

`ang n W` is the angle `0.W₁⋯W_m` whose binary expansion repeats the words `W₁, …, W_m` of `n`
digits. That the two rays at
the root of `S` have the angles `0.A^{q-1}B` and `0.A^{q-2}BA` is Douady's tuning rule (accepted);
the arithmetic
of these angles is proved here. -/

@[expose] public section

namespace MLC.Sib

/-- the integer with the binary word `W₁⋯W_m` -/
def val (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: W => w * 2 ^ (n * W.length) + val n W

/-- the angle `0.W₁⋯W_m` -/
noncomputable def ang (n : ℕ) (W : List ℕ) : ℝ := val n W / ((2 : ℝ) ^ (n * W.length) - 1)

lemma val_append (n : ℕ) (V W : List ℕ) :
    val n (V ++ W) = val n V * 2 ^ (n * W.length) + val n W := by
  induction V with
  | nil => simp [val]
  | cons v V ih =>
    simp only [List.cons_append, val, ih, List.length_append, mul_add, pow_add]; ring

lemma val_replicate (n A m : ℕ) :
    (val n (List.replicate m A) : ℝ) * (2 ^ n - 1) = A * (2 ^ (n * m) - 1) := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    simp only [List.replicate_succ, val, List.length_replicate]
    push_cast
    rw [add_mul, ih, mul_add n m 1, pow_add, mul_one]; ring

section
variable {n A B : ℕ} (hn : 1 ≤ n)
include hn

lemma two_pow_sub_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < 2 ^ (n * m) - 1 := by
  have : 1 ≤ n * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have : (2 : ℝ) ^ 1 ≤ 2 ^ (n * m) := pow_le_pow_right₀ (by norm_num) this
  linarith

/-- (14.2) for one digit `B`: the angle `γ_j = 0.A^{j-1} B A^{q-j}`. -/
theorem ang_sub {q j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q) :
    ang n (List.replicate (j - 1) A ++ B :: List.replicate (q - j) A) -
        A / ((2 : ℝ) ^ n - 1) =
      2 ^ (n * (q - j)) * ((B : ℝ) - A) / (2 ^ (n * q) - 1) :=
  by
  have hq := two_pow_sub_pos hn (h1.trans hj)
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  have hlen : (List.replicate (j - 1) A ++ B :: List.replicate (q - j) A).length = q := by
    simp; omega
  rw [ang, hlen, val_append, div_sub_div _ _ hq.ne' h0.ne',
    div_eq_div_iff (by positivity) hq.ne']
  simp only [val, List.length_cons, List.length_replicate]
  push_cast
  have e1 := val_replicate n A (j - 1)
  have e2 := val_replicate n A (q - j)
  have e3 : (2 : ℝ) ^ (n * q) = 2 ^ (n * (j - 1)) * 2 ^ (n * (q - j)) * 2 ^ n :=
    by
    rw [← pow_add, ← pow_add]; congr 1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [Nat.add_sub_cancel_left]; ring
  have e4 : (2 : ℝ) ^ (n * (q - j + 1)) = 2 ^ (n * (q - j)) * 2 ^ n := by
    rw [mul_add, pow_add, mul_one]
  rw [e4, e3]
  linear_combination
    (2 ^ (n * (q - j)) * 2 ^ n * (2 ^ (n * (j - 1)) * 2 ^ (n * (q - j)) * 2 ^ n - 1)) * e1 +
      (2 ^ (n * (j - 1)) * 2 ^ (n * (q - j)) * 2 ^ n - 1) * e2

/-- the angle `γ_j` of Proposition 14.1(c), as a number -/
noncomputable def gam (n A B q j : ℕ) : ℝ :=
  A / ((2 : ℝ) ^ n - 1) + 2 ^ (n * (q - j)) * ((B : ℝ) - A) / (2 ^ (n * q) - 1)

variable (hAB : A < B) (hB : B < 2 ^ n - 1)
include hAB hB

/-- (14.1) -/
theorem gam_bounds {q j : ℕ} (hq2 : 2 ≤ q) (h1 : 1 ≤ j) (hj : j ≤ q) :
    0 < gam n A B q j - A / ((2 : ℝ) ^ n - 1) ∧
      gam n A B q j - A / ((2 : ℝ) ^ n - 1) < 1 / 2 ^ (n * (j - 1)) ∧
        gam n A B q j < B / ((2 : ℝ) ^ n - 1) :=
  by
  have hq := two_pow_sub_pos hn (h1.trans hj)
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  have hBA : (0 : ℝ) < (B : ℝ) - A := sub_pos.2 (by exact_mod_cast hAB)
  have hB' : (B : ℝ) - A < 2 ^ n - 1 :=
    by
    have h2 : B + 1 < 2 ^ n := by omega
    have h3 : (B : ℝ) + 1 < 2 ^ n := by exact_mod_cast h2
    have := A.cast_nonneg (α := ℝ); linarith
  have e3 : (2 : ℝ) ^ (n * q) = 2 ^ (n * (j - 1)) * (2 ^ (n * (q - j)) * 2 ^ n) :=
    by
    rw [← pow_add, ← pow_add]; congr 1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [Nat.add_sub_cancel_left]; ring
  have p1 : (1 : ℝ) ≤ 2 ^ (n * (j - 1)) := one_le_pow₀ (by norm_num)
  have p2 : (1 : ℝ) ≤ 2 ^ (n * (q - j)) := one_le_pow₀ (by norm_num)
  have p3 : (1 : ℝ) < 2 ^ n := by linarith
  have key : (2 : ℝ) ^ (n * (q - j)) * (2 ^ n - 1) * 2 ^ (n * (j - 1)) ≤ 2 ^ (n * q) - 1 :=
    by rw [e3]; nlinarith [mul_le_mul p1 p2 zero_le_one (by linarith)]
  unfold gam
  refine ⟨by rw [add_sub_cancel_left]; positivity, ?_, ?_⟩
  · rw [add_sub_cancel_left, div_lt_div_iff₀ hq (by positivity), one_mul]
    refine lt_of_lt_of_le ?_ key
    gcongr
  · have : 2 ^ (n * (q - j)) * ((B : ℝ) - A) / (2 ^ (n * q) - 1) < (B - A) / (2 ^ n - 1) :=
      by
      rw [div_lt_div_iff₀ hq h0]
      have h5 : (2 : ℝ) ^ (n * (q - j)) * (2 ^ n - 1) < 2 ^ (n * q) - 1 :=
        by
        rw [e3]
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have : (1 : ℝ) < 2 ^ (n * (q - j)) :=
            one_lt_pow₀ (by norm_num) (Nat.mul_ne_zero (by omega) (by omega))
          nlinarith [mul_le_mul_of_nonneg_right p1
              (by positivity : (0 : ℝ) ≤ 2 ^ (n * (q - j)) * 2 ^ n)]
        · have h6 : (2 : ℝ) ≤ 2 ^ (n * (j - 1)) := by
            calc
              (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ _ :=
                pow_le_pow_right₀ (by norm_num)
                  (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
          nlinarith [mul_le_mul_of_nonneg_right h6
              (by positivity : (0 : ℝ) ≤ 2 ^ (n * (q - j)) * 2 ^ n)]
      calc
        _ = (2 ^ (n * (q - j)) * (2 ^ n - 1)) * ((B : ℝ) - A) := by ring
        _ < (2 ^ (n * q) - 1) * ((B : ℝ) - A) := by gcongr
        _ = _ := by ring
    rw [show (B : ℝ) / (2 ^ n - 1) = A / (2 ^ n - 1) + (B - A) / (2 ^ n - 1) by
        rw [← add_div]; ring_nf]
    linarith

omit hB hAB in
/-- the recursion in (14.1): `γ_{j+1} = (A + γ_j)/2^n` -/
theorem gam_succ {q j : ℕ} (hj : j < q) :
    gam n A B q (j + 1) = (A + gam n A B q j) / 2 ^ n := by
  have hq := two_pow_sub_pos hn (show 1 ≤ q by omega)
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  have e : (2 : ℝ) ^ (n * (q - j)) = 2 ^ (n * (q - (j + 1))) * 2 ^ n := by
    rw [← pow_add]; congr 1; rw [show q - j = q - (j + 1) + 1 by omega]; ring
  have h1 := h0.ne'
  have h2 := hq.ne'
  unfold gam
  rw [e]; field_simp; ring

omit hB hAB in
/-- Proposition 14.1(c): `γ_j ≡ 2^{(q-j)n} γ`, `γ = γ_q`, modulo `1`. -/
theorem gam_double {q j : ℕ} (_hj : j ≤ q) :
    ∃ m : ℤ, 2 ^ (n * (q - j)) * gam n A B q q = gam n A B q j + m :=
  by
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  obtain ⟨m, hm⟩ : ((2 : ℤ) ^ n - 1) ∣ 2 ^ (n * (q - j)) - 1 := by
    rw [pow_mul]
    simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ n) 1 (q - j)
  have hm' : (2 : ℝ) ^ (n * (q - j)) - 1 = (2 ^ n - 1) * m := by exact_mod_cast hm
  refine ⟨A * m, ?_⟩
  have e : (2 : ℝ) ^ (n * (q - j)) = 1 + (2 ^ n - 1) * m := by linarith
  unfold gam
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul, mul_add, mul_div_assoc', mul_div_assoc']
  have h3 : (2 : ℝ) ^ (n * (q - j)) * A / (2 ^ n - 1) = A / (2 ^ n - 1) + A * m := by
    rw [e]; have := h0.ne'; field_simp
  rw [h3]; push_cast; ring

omit hB hAB in
/-- **Proposition 14.1(d)**, `1 ≤ j < q`: `2^{(q-j)n-1} γ ≡ 2^{n-1} ϑ₀ + (γ_j - ϑ₀)/2` modulo `1`.
-/
theorem half_angle {q j : ℕ} (hj : j < q) : ∃ m : ℤ,
    2 ^ (n * (q - j) - 1) * gam n A B q q
      = 2 ^ (n - 1) * (A / ((2 : ℝ) ^ n - 1)) + (gam n A B q j - A / (2 ^ n - 1)) / 2 + m := by
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  -- the digit before the expansion of `γ_j` is the last digit of `A`
  obtain ⟨m, hm⟩ := gam_double (A := A) (B := B) hn (show j + 1 ≤ q by omega)
  have e1 : (2 : ℝ) ^ (n * (q - j) - 1) = 2 ^ (n * (q - (j + 1))) * 2 ^ (n - 1) := by
    rw [← pow_add]; congr 1
    rw [show q - j = q - (j + 1) + 1 by omega, mul_add, mul_one, Nat.add_sub_assoc hn]
  have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  refine ⟨2 ^ (n - 1) * m, ?_⟩
  rw [e1, mul_right_comm, hm, gam_succ hn hj]
  have h1 := h0.ne'
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  push_cast
  have e3 : (A : ℝ) / (2 ^ n - 1) * 2 ^ (n - 1) = A / 2 + A / (2 ^ n - 1) / 2 := by
    rw [e2] at h1 ⊢; field_simp; ring
  rw [add_mul, div_mul_eq_mul_div, e2]
  rw [e2] at e3
  have e4 : (A + gam n A B q j) * 2 ^ (n - 1) / (2 * 2 ^ (n - 1)) = (A + gam n A B q j) / 2 := by
    field_simp
  rw [e4]; linear_combination -e3

omit hB hAB in
/--
**Proposition 14.1(d)**, `j = 0`: `2^{qn-1} γ ≡ 2^{n-1} ϑ₀ + 1/2 + (γ - ϑ₀)/2` modulo `1`, as `B -
A` is odd.
-/
theorem half_angle_zero {q : ℕ} (hq1 : 1 ≤ q) (hodd : Odd ((B : ℤ) - A)) :
    ∃ m : ℤ,
      2 ^ (n * q - 1) * gam n A B q q =
        2 ^ (n - 1) * (A / ((2 : ℝ) ^ n - 1)) + 1 / 2 +
            (gam n A B q q - A / (2 ^ n - 1)) / 2 +
          m :=
  by
  have h0 := two_pow_sub_pos hn (le_refl 1)
  have hq := two_pow_sub_pos hn hq1
  rw [mul_one] at h0
  have hnq : 1 ≤ n * q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨m, hm⟩ := gam_double (n := n) (A := A) (B := B) hn (show 1 ≤ q by omega)
  obtain ⟨u, hu⟩ := hodd
  have hu' : (B : ℝ) - A = 2 * u + 1 := by exact_mod_cast hu
  have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have e5 : (2 : ℝ) ^ (n * q) = 2 * 2 ^ (n * q - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨v, hv⟩ : ((2 : ℤ) ^ n - 1) ∣ 2 ^ (n * q) - 2 ^ n :=
    by
    have h1 : (2 : ℤ) ^ (n * q) - 2 ^ n = 2 ^ n * ((2 ^ n) ^ (q - 1) - 1) := by
      rw [mul_sub, ← pow_succ', show q - 1 + 1 = q by omega, ← pow_mul, mul_one]
    rw [h1];
    exact Dvd.dvd.mul_left (by simpa using sub_dvd_pow_sub_pow ((2 : ℤ) ^ n) 1 (q - 1)) _
  have hv' : (2 : ℝ) ^ (n * q) - 2 ^ n = (2 ^ n - 1) * v := by exact_mod_cast hv
  obtain ⟨v', hv2⟩ : ∃ v' : ℤ, v = 2 * v' ∨ (v = 2 * v' + 1) := ⟨v / 2, by omega⟩
  have hveven : Even v :=
    by
    have h1 : Even (((2 : ℤ) ^ n - 1) * v) :=
      by
      rw [← hv]
      exact
        ((even_two).pow_of_ne_zero (by positivity)).sub
          ((even_two).pow_of_ne_zero (by omega))
    rcases Int.even_mul.1 h1 with h2 | h2
    · exfalso
      have h3 : Even ((2 : ℤ) ^ n) := (even_two).pow_of_ne_zero (by omega)
      have := h3.sub h2
      rw [sub_sub_cancel] at this; exact absurd this (by decide)
    · exact h2
  obtain ⟨w, hw⟩ := hveven
  have hw' : (v : ℝ) = 2 * w := by exact_mod_cast (by omega : v = 2 * w)
  refine ⟨A * w + u, ?_⟩
  have h1 := h0.ne'
  have h2 := hq.ne'
  have e6 : (2 : ℝ) ^ (n * q - 1) = 2 ^ (n - 1) + (2 ^ n - 1) * w := by
    rw [hw'] at hv'
    linarith
  have e7 :
    ((B : ℝ) - A) / (2 ^ (n * q) - 1) * 2 ^ (n * q - 1) =
      (B - A) / 2 + (B - A) / (2 ^ (n * q) - 1) / 2 :=
    by rw [e5] at h2 ⊢; field_simp; ring
  unfold gam
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
  have e8 :
    (2 : ℝ) ^ (n * q - 1) * (A / (2 ^ n - 1)) = 2 ^ (n - 1) * (A / (2 ^ n - 1)) + A * w :=
    by rw [e6]; field_simp
  rw [mul_add, e8]
  push_cast
  linear_combination e7 + (1 / 2 : ℝ) * hu'

omit hB in
/--
**Proposition 14.1(a)**, parity. `hshort` is ACCEPTED [Mil00b, Lemma 2.6]: the characteristic arc
is the shortest
complementary arc; the two rays of angles `2^{n-1} ϑ₀`, `2^{n-1} ϑ₁` land at the same point.
-/
theorem odd_sub
    (hshort :
      ∀ m : ℤ,
        (2 : ℝ) ^ (n - 1) * (B / (2 ^ n - 1)) - 2 ^ (n - 1) * (A / (2 ^ n - 1)) ≠ m →
          ((B : ℝ) - A) / (2 ^ n - 1) ≤
            |(2 : ℝ) ^ (n - 1) * (B / (2 ^ n - 1)) - 2 ^ (n - 1) * (A / (2 ^ n - 1)) - m|) :
    Odd ((B : ℤ) - A) := by
  have h0 := two_pow_sub_pos hn (le_refl 1)
  rw [mul_one] at h0
  by_contra hne
  rw [Int.not_odd_iff_even] at hne
  obtain ⟨m, hm⟩ := hne
  have hm' : (B : ℝ) - A = m + m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((B : ℝ) - A) / (2 ^ n - 1) :=
    div_pos (sub_pos.2 (by exact_mod_cast hAB)) h0
  have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have key :
    (2 : ℝ) ^ (n - 1) * (B / (2 ^ n - 1)) - 2 ^ (n - 1) * (A / (2 ^ n - 1)) =
      m + ((B : ℝ) - A) / (2 ^ n - 1) / 2 :=
    by
    have h1 := h0.ne'
    have h4 :
      ∀ y : ℝ, (2 : ℝ) ^ (n - 1) * (y / (2 ^ n - 1)) = y / 2 + y / (2 ^ n - 1) / 2 :=
      fun y => by
      have h5 := div_mul_cancel₀ y h1
      rw [e2] at h5 ⊢; linear_combination (1 / 2 : ℝ) * h5
    rw [h4, h4, sub_div]; linarith
  have h3 := hshort m (by rw [key]; intro h; linarith)
  rw [key, add_sub_cancel_left, abs_of_pos (by positivity)] at h3
  linarith

end
end MLC.Sib
