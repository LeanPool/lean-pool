/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Exact numbers and enclosures

The searches of the lower bounds compute with integers only. `Quad` is a number `a + b √3` with `a`
and `b` integers, and `Enclosure` an interval whose ends are integers divided by `2 ^ 80`.
-/

@[expose] public section

namespace MohrMascheroni

/-- The number `a + b √3`. -/
structure Quad where
  /-- The rational part. -/
  a : ℤ
  /-- The coefficient of `√3`. -/
  b : ℤ
deriving DecidableEq

namespace Quad

/-- The real number. -/
noncomputable def val (q : Quad) : ℝ := q.a + q.b * √3

/-- The sum. -/
def add (p q : Quad) : Quad := ⟨p.a + q.a, p.b + q.b⟩
/-- The difference. -/
def sub (p q : Quad) : Quad := ⟨p.a - q.a, p.b - q.b⟩
/-- The product. -/
def mul (p q : Quad) : Quad := ⟨p.a * q.a + 3 * (p.b * q.b), p.a * q.b + p.b * q.a⟩
/-- The opposite. -/
def neg (p : Quad) : Quad := ⟨-p.a, -p.b⟩
/-- An integer multiple. -/
def smul (k : ℤ) (p : Quad) : Quad := ⟨k * p.a, k * p.b⟩

variable (p q : Quad)

theorem val_add : (p.add q).val = p.val + q.val := by simp [val, add]; ring
theorem val_sub : (p.sub q).val = p.val - q.val := by simp [val, sub]; ring
theorem val_neg : p.neg.val = -p.val := by simp [val, neg]; ring
theorem val_smul (k : ℤ) : (p.smul k).val = k * p.val := by simp [val, smul]; ring
theorem val_mul : (p.mul q).val = p.val * q.val := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [val, mul]
  push_cast
  linear_combination -(p.b * q.b : ℝ) * h

/-- An integer with the sign of the number. -/
def sign (p : Quad) : ℤ := p.a * |p.a| + 3 * (p.b * |p.b|)

theorem val_nonneg {p : Quad} (h : 0 ≤ p.sign) : 0 ≤ p.val := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h4 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (0 : ℝ) ≤ p.a * |(p.a : ℝ)| + 3 * (p.b * |(p.b : ℝ)|) := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ p.a * |(p.a : ℝ)| + (p.b * √3) * |p.b * √3| := by
    rw [abs_mul, abs_of_pos h4]
    linear_combination h1 - (p.b * |(p.b : ℝ)|) * h3
  rw [val]
  generalize (p.a : ℝ) = x at *
  generalize (p.b : ℝ) * √3 = y at *
  by_contra! h5
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h2; nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h2; nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h2
    nlinarith [mul_pos_of_neg_of_neg h5 h5, sq_nonneg (x - y)]

theorem sign_neg : p.neg.sign = -p.sign := by simp [sign, neg]; ring

theorem val_neg_of_sign {p : Quad} (h : p.sign < 0) : p.val < 0 := by
  have h1 : 0 ≤ p.neg.val := val_nonneg (by rw [sign_neg]; omega)
  rw [val_neg] at h1
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ ?_
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h4 : (p.a : ℝ) = -(p.b * √3) := by rw [val] at h0; linarith
  have h5 : (p.a : ℝ) * |(p.a : ℝ)| + 3 * (p.b * |(p.b : ℝ)|) = 0 := by
    rw [h4, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    linear_combination -(p.b * |(p.b : ℝ)|) * h3
  have h6 : p.sign = 0 := by exact_mod_cast h5
  omega

end Quad

/-- An interval with the ends `lo / 2 ^ 80` and `hi / 2 ^ 80`. -/
structure Enclosure where
  /-- The lower end. -/
  lo : ℤ
  /-- The upper end. -/
  hi : ℤ

namespace Enclosure

/-- The scale `2 ^ 80`. -/
def scale : ℤ := 1208925819614629174706176

/-- The integer part of `√3 · 2 ^ 80`. -/
def rootThree : ℤ := 2093920942154385339393396

theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

/-- The real number is in the interval. -/
def Mem (x : ℝ) (i : Enclosure) : Prop := (i.lo : ℝ) ≤ x * scale ∧ x * scale ≤ i.hi

/-- The interval around an exact number. -/
def ofQuad (q : Quad) : Enclosure :=
  let m := q.a * scale + q.b * rootThree
  if 0 ≤ q.b then ⟨m, m + q.b⟩ else ⟨m + q.b, m⟩

theorem mem_ofQuad (q : Quad) : Mem q.val (ofQuad q) := by
  have h1 : (rootThree : ℝ) ≤ √3 * scale := by
    rw [← div_le_iff₀ scale_pos]
    exact Real.le_sqrt_of_sq_le (by norm_num [rootThree, scale])
  have h2 : √3 * scale ≤ rootThree + 1 := by
    rw [← le_div_iff₀ scale_pos]
    exact Real.sqrt_le_iff.2 ⟨by norm_num [rootThree, scale], by norm_num [rootThree, scale]⟩
  rw [ofQuad, Quad.val]
  split_ifs with h
  · have h3 : (0 : ℝ) ≤ q.b := by exact_mod_cast h
    constructor <;> push_cast <;> nlinarith
  · have h3 : (q.b : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    constructor <;> push_cast <;> nlinarith

/-- The sum. -/
def add (i j : Enclosure) : Enclosure := ⟨i.lo + j.lo, i.hi + j.hi⟩
/-- The difference. -/
def sub (i j : Enclosure) : Enclosure := ⟨i.lo - j.hi, i.hi - j.lo⟩
/-- The opposite. -/
def neg (i : Enclosure) : Enclosure := ⟨-i.hi, -i.lo⟩

variable {x y : ℝ} {i j : Enclosure}

theorem mem_add (hx : Mem x i) (hy : Mem y j) : Mem (x + y) (i.add j) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [add] <;> push_cast <;> linarith

theorem mem_sub (hx : Mem x i) (hy : Mem y j) : Mem (x - y) (i.sub j) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [sub] <;> push_cast <;> linarith

theorem mem_neg (hx : Mem x i) : Mem (-x) i.neg := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> simp only [neg] <;> push_cast <;> linarith

/-- Ends at the scale `2 ^ 160`, rounded outwards to the scale `2 ^ 80`. -/
def rescale (lo hi : ℤ) : Enclosure := ⟨lo / scale, hi / scale + 1⟩

theorem mem_rescale {lo hi : ℤ} (h1 : (lo : ℝ) ≤ x * scale * scale)
    (h2 : x * scale * scale ≤ hi) : Mem x (rescale lo hi) := by
  have hs : (0 : ℤ) < scale := by decide
  have h3 : ((lo / scale : ℤ) : ℝ) * scale ≤ lo := by
    exact_mod_cast Int.ediv_mul_le lo hs.ne'
  have h4 : (hi : ℝ) ≤ ((hi / scale : ℤ) + 1 : ℝ) * scale := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self hi hs).le
  constructor
  · exact le_of_mul_le_mul_right (h3.trans h1) scale_pos
  · simp only [rescale]
    push_cast
    exact le_of_mul_le_mul_right (h2.trans h4) scale_pos

/-- The product with a nonnegative number. -/
def mulNonneg (i j : Enclosure) : Enclosure :=
  rescale (if 0 ≤ j.lo then i.lo * j.lo else i.hi * j.lo)
    (if 0 ≤ j.hi then i.hi * j.hi else i.lo * j.hi)

theorem mem_mulNonneg (hx : Mem x i) (hy : Mem y j) (h0 : 0 ≤ x) :
    Mem (x * y) (mulNonneg i j) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have hs := scale_pos
  have h5 : 0 ≤ x * scale := by positivity
  have h6 : x * y * scale * scale = (x * scale) * (y * scale) := by ring
  refine mem_rescale ?_ ?_ <;> rw [h6] <;> split_ifs with h
  · have h7 : (0 : ℝ) ≤ j.lo := by exact_mod_cast h
    push_cast; nlinarith
  · have h7 : (j.lo : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast; nlinarith
  · have h7 : (0 : ℝ) ≤ j.hi := by exact_mod_cast h
    push_cast; nlinarith
  · have h7 : (j.hi : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
    push_cast; nlinarith

/-- The square. -/
def sq (i : Enclosure) : Enclosure :=
  if 0 ≤ i.lo then rescale (i.lo * i.lo) (i.hi * i.hi)
  else if i.hi ≤ 0 then rescale (i.hi * i.hi) (i.lo * i.lo)
  else rescale 0 (i.lo * i.lo + i.hi * i.hi)

theorem mem_sq (hx : Mem x i) : Mem (x * x) i.sq := by
  obtain ⟨h1, h2⟩ := hx
  have h6 : x * x * scale * scale = (x * scale) * (x * scale) := by ring
  rw [sq]
  split_ifs with h h'
  · have h7 : (0 : ℝ) ≤ i.lo := by exact_mod_cast h
    refine mem_rescale ?_ ?_ <;> rw [h6] <;> push_cast <;> nlinarith
  · have h7 : (i.hi : ℝ) ≤ 0 := by exact_mod_cast h'
    refine mem_rescale ?_ ?_ <;> rw [h6] <;> push_cast <;> nlinarith
  · refine mem_rescale ?_ ?_ <;> rw [h6] <;> push_cast
    · exact mul_self_nonneg _
    · rcases le_total 0 (x * scale) with h0 | h0 <;> nlinarith [mul_self_nonneg (i.lo : ℝ),
        mul_self_nonneg (i.hi : ℝ)]

/-- The inverse of a positive number, when the lower end is positive. -/
def inv (i : Enclosure) : Enclosure := ⟨scale * scale / i.hi, scale * scale / i.lo + 1⟩

theorem mem_inv (hx : Mem x i) (h0 : 0 < i.lo) : Mem x⁻¹ i.inv := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : (0 : ℝ) < i.lo := by exact_mod_cast h0
  have hs := scale_pos
  have h4 : 0 < x * scale := h3.trans_le h1
  have hx0 : 0 < x := pos_of_mul_pos_left h4 hs.le
  have h5 : (0 : ℝ) < i.hi := h4.trans_le h2
  have h5' : 0 < i.hi := by exact_mod_cast h5
  have h6 : x⁻¹ * scale = scale * scale / (x * scale) := by field_simp
  rw [Mem, h6]
  constructor
  · rw [le_div_iff₀ h4]
    have h7 : ((scale * scale / i.hi : ℤ) : ℝ) * i.hi ≤ scale * scale := by
      exact_mod_cast Int.ediv_mul_le (scale * scale) h5'.ne'
    have h8 : (0 : ℝ) ≤ ((scale * scale / i.hi : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (by decide) h5'.le
    exact (mul_le_mul_of_nonneg_left h2 h8).trans h7
  · rw [div_le_iff₀ h4]
    have h7 : (scale * scale : ℝ) ≤ (((scale * scale / i.lo : ℤ) : ℝ) + 1) * i.lo := by
      exact_mod_cast (Int.lt_ediv_add_one_mul_self (scale * scale) h0).le
    have h8 : (0 : ℝ) ≤ ((scale * scale / i.lo : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (by decide) h0.le
    simp only [inv]
    push_cast
    exact h7.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- Steps of Newton's method for the square root. Nothing is claimed of the result. -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | k + 1, g => let g' := (g + n / g) / 2; if g ≤ g' then g else newton n k g'

/-- A number whose square is at most `n`. -/
def rootBelow (n : ℕ) : ℕ :=
  let g := newton n 200 (2 ^ (Nat.log2 n / 2 + 1))
  if g * g ≤ n then g else 0

/-- A number whose square is at least `n`. -/
def rootAbove (n : ℕ) : ℕ :=
  let g := rootBelow n + 1
  if n ≤ g * g then g else n

theorem rootBelow_sq (n : ℕ) : rootBelow n * rootBelow n ≤ n := by
  rw [rootBelow]
  dsimp only
  split_ifs with h
  · exact h
  · simp

theorem le_rootAbove_sq (n : ℕ) : n ≤ rootAbove n * rootAbove n := by
  rw [rootAbove]
  dsimp only
  split_ifs with h
  · exact h
  · exact Nat.le_mul_self n

/-- The square root of a nonnegative number. -/
def sqrt (i : Enclosure) : Enclosure :=
  ⟨rootBelow (i.lo.toNat * scale.toNat), rootAbove (i.hi.toNat * scale.toNat)⟩

theorem mem_sqrt (hx : Mem (x * x) i) (h0 : 0 ≤ x) : Mem x i.sqrt := by
  obtain ⟨h1, h2⟩ := hx
  have hs := scale_pos
  have h3 : 0 ≤ x * scale := by positivity
  have hsc : ((scale.toNat : ℕ) : ℝ) = scale := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ scale by decide)
  have h4 : ((i.lo.toNat : ℕ) : ℝ) ≤ x * x * scale := by
    have h5 : ((i.lo.toNat : ℕ) : ℝ) = max (i.lo : ℝ) 0 := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.ofNat_toNat i.lo)
    rw [h5]
    exact max_le h1 (by positivity)
  have h5 : x * x * scale ≤ ((i.hi.toNat : ℕ) : ℝ) :=
    h2.trans (by exact_mod_cast Int.self_le_toNat i.hi)
  constructor
  · refine abs_le_of_sq_le_sq' ?_ h3 |>.2
    have h6 : ((rootBelow (i.lo.toNat * scale.toNat) : ℕ) : ℝ) *
        (rootBelow (i.lo.toNat * scale.toNat) : ℕ) ≤ i.lo.toNat * scale.toNat := by
      exact_mod_cast rootBelow_sq _
    rw [hsc] at h6
    simp only [sqrt, Int.cast_natCast]
    nlinarith
  · refine abs_le_of_sq_le_sq' ?_ (by simp [sqrt]) |>.2
    have h6 : (i.hi.toNat : ℝ) * scale.toNat ≤ ((rootAbove (i.hi.toNat * scale.toNat) : ℕ) : ℝ) *
        (rootAbove (i.hi.toNat * scale.toNat) : ℕ) := by
      exact_mod_cast le_rootAbove_sq _
    rw [hsc] at h6
    simp only [sqrt, Int.cast_natCast]
    nlinarith

/-- The two intervals have no common point. -/
def disjoint (i j : Enclosure) : Bool := decide (i.hi < j.lo) || decide (j.hi < i.lo)

theorem ne_of_disjoint (hx : Mem x i) (hy : Mem y j) (h : disjoint i j = true) : x ≠ y := by
  rintro rfl
  rw [disjoint, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  rcases h with h | h
  · have : (i.hi : ℝ) < j.lo := by exact_mod_cast h
    linarith
  · have : (j.hi : ℝ) < i.lo := by exact_mod_cast h
    linarith

end Enclosure

end MohrMascheroni
