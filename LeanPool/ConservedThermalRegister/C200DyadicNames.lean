/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SourceDP

/-! # Fixed physical parameter names actually emitting finite boxes
A conventional signed dyadic name gives a p+2-bit approximation to each original fixed
parameter. Odd bracket numerators allow the emitted center/cold/hot rationals to stay in
lowest terms with power-of-two denominators. -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
open C200.Coding.Resource
/-- A signed fixed-point output at b fraction bits (one last-bit error allowed). -/
def Names (f : ℕ → ℤ) (x : ℝ) : Prop :=
  ∀ b, |(f b : ℝ) - 2 ^ b * x| ≤ 1
/-- Common denominator, two guard bits plus one parity-enforcing shift. -/
def denom (p : ℕ) : ℕ :=
  2 ^ (p + 3)
/-- Odd numerator around the widened center, below if the upper switch is false. -/
def center (z : ℤ) (upper : Bool) : ℤ :=
  if upper then 2 * z + 3 else 2 * z - 3
/-- Rational endpoint emitted directly from the physical fixed-point word. -/
def bound (f : ℕ → ℤ) (p : ℕ) (upper : Bool) : ℚ :=
  (center (f (p + 2)) upper : ℚ) / denom p
/-- Paired parameter box, using precisely the two physical scalar names, no thermal oracle. -/
def box (fu fT : ℕ → ℤ) (p : ℕ) : Box :=
  ⟨bound fu p false, bound fu p true, bound fT p false, bound fT p true⟩
private theorem side₀ {f : ℕ → ℤ} {x : ℝ} (ok : Names f x) (p : ℕ) :
    ((bound f p false : ℚ) : ℝ) ≤ x ∧ x ≤ (bound f p true : ℚ) :=
  by
  have s := abs_le.mp (ok (p + 2))
  have den : 0 < ((denom p : ℕ) : ℝ) := by dsimp [denom]; positivity
  simp only [bound, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [div_le_iff₀ den, le_div_iff₀ den]
  have d : ((denom p : ℕ) : ℝ) = 2 ^ (p + 2) * 2 := by simp [denom, pow_succ (2 : ℝ) (p + 2)]
  rw [d];
  simp only [center, Bool.false_eq_true, ite_false, ite_true, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  constructor <;> nlinarith only [s.1, s.2]
private theorem full_width (f : ℕ → ℤ) (p : ℕ) :
    bound f p true - bound f p false ≤ (1 / 2 : ℚ) ^ p :=
  by
  unfold bound;
  simp only [center, ite_true, Bool.false_eq_true, ite_false, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  rw [← sub_div, div_le_iff₀ (by dsimp [denom]; positivity)]
  simp only [denom, pow_add, div_pow, one_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have e : ((1 : ℚ) / 2 ^ p) * (2 ^ p * 2 ^ 3) = 8 := by field_simp; norm_num
  rw [e]; linarith
/-- Every emitted box brackets the original real parameters to the requested absolute width.
-/
theorem valid {fu fT : ℕ → ℤ} {u T : ℝ} (hu : Names fu u) (ht : Names fT T) (p : ℕ) :
    (box fu fT p).Valid u T ((1 / 2 : ℚ) ^ p) := by
  exact
    ⟨(side₀ hu p).1, (side₀ hu p).2, (side₀ ht p).1, (side₀ ht p).2, full_width fu p,
      full_width fT p⟩
/-- For a fixed real, every signed fixed-point word grows at most one integer bit per
fractional precision bit up to a fixed offset; height is not a free oracle. -/
theorem name_height {f : ℕ → ℤ} {x : ℝ} (ok : Names f x) :
    ∃ c : ℕ, ∀ p, (f p).natAbs ≤ 2 ^ (p + c) :=
  by
  obtain ⟨t, ht⟩ := exists_nat_gt (|x| + 1)
  let c := t + 1
  have maj : |x| + 1 ≤ (2 : ℝ) ^ c :=
    ht.le.trans
      (by
        exact_mod_cast
          (Nat.lt_two_pow_self (n := t)).le.trans
            (Nat.pow_le_pow_right (by decide) (by dsimp [c]; omega)))
  refine ⟨c, fun p => ?_⟩
  have s : |(f p : ℝ)| ≤ 1 + 2 ^ p * |x| :=
    by
    have e := abs_add_le ((f p : ℝ) - 2 ^ p * x) (2 ^ p * x)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)] at e
    exact e.trans (add_le_add (ok p) le_rfl)
  have a : 1 ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have b := mul_le_mul_of_nonneg_left maj (by positivity : 0 ≤ (2 : ℝ) ^ p)
  have g : |(f p : ℝ)| ≤ (2 : ℝ) ^ (p + c) := by rw [pow_add]; nlinarith only [s, a, b]
  have zz : (((f p).natAbs : ℕ) : ℝ) = |(f p : ℝ)| := by
    have e := congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (f p));
    simpa only [Int.cast_natCast, Int.cast_abs] using e
  rw [← zz] at g; exact_mod_cast g
end C200.Coding.InnerBits.Parameter.Dyadic
