/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Signed intervals for the marked character calculation -/

public section

namespace Lieb.Tableau

/-- Signed endpoints in units of `2⁻⁴⁸`. -/
structure Box where
  /-- The signed lower endpoint in units of the interval scale. -/
  lo : ℤ
  /-- The signed upper endpoint in units of the interval scale. -/
  hi : ℤ
deriving Repr

namespace Box

/-- The fixed-point denominator for signed-character interval bounds. -/
@[expose] def scale : ℕ := 2^48
theorem scale_pos : 0 < scale := by decide

/-- Whether a complex value is real and lies between the decoded endpoints. -/
@[expose] def Contains (a : Box) (x : ℂ) : Prop :=
  ∃ r : ℝ, x = ↑r ∧ a.lo ≤ (scale : ℝ) * r ∧ (scale : ℝ) * r ≤ a.hi

/-- The exact enclosure of zero. -/
@[expose] def zero : Box := ⟨0, 0⟩
/-- The interval sum obtained by adding corresponding endpoints. -/
@[expose] def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
/-- The interval under sign reversal, exchanging the roles of its endpoints. -/
@[expose] def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
/-- An enclosure of all differences between elements of the two intervals. -/
@[expose] def sub (a b : Box) : Box := a.add b.neg
/-- The interval scaled by a nonnegative integer. -/
@[expose] def times (m : ℕ) (a : Box) : Box := ⟨m * a.lo, m * a.hi⟩

/-- The rounded-down quotient bound with positive denominator between l and h. -/
@[expose] def floorDiv (l h : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then a / (l : ℤ) else a / (h : ℤ)

/-- An outward-rounded enclosure after division by a positive denominator in the given interval. -/
@[expose] def divide (l h : ℕ) (a : Box) : Box :=
  ⟨floorDiv l h a.lo, -floorDiv l h (-a.hi)⟩

/-- The interval product with the common fixed-point scale restored by outward rounding. -/
@[expose] def product (a b : Box) : Box :=
  divide scale scale
    ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
     max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

/-- The enclosure obtained by summing the first m intervals. -/
@[expose] def sum : (m : ℕ) → (ℕ → Box) → Box
  | 0, _ => zero
  | m+1, f => (sum m f).add (f m)

/-- An upper bound on the absolute value of any member, in fixed-point units. -/
@[expose] def magnitude (a : Box) : ℕ := (max (-a.lo) a.hi).toNat

variable {a b : Box} {x y : ℂ}

theorem contains_zero : zero.Contains 0 := by exact ⟨0, by simp [zero]⟩

theorem Contains.add (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  obtain ⟨s,rfl,hs,hs'⟩ := hb
  refine ⟨r+s, by simp, ?_⟩
  simp only [Box.add, Int.cast_add, mul_add]
  exact ⟨add_le_add hr hs, add_le_add hr' hs'⟩

theorem Contains.neg (ha : a.Contains x) : a.neg.Contains (-x) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  exact ⟨-r, by simp, by simpa [Box.neg] using And.intro (neg_le_neg hr') (neg_le_neg hr)⟩

theorem Contains.sub (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Contains.times (ha : a.Contains x) (m : ℕ) : (times m a).Contains (m*x) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  refine ⟨m*r, by simp, ?_⟩
  simp only [Box.times, Int.cast_mul, Int.cast_natCast, mul_left_comm (scale : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)⟩

theorem floorDiv_le {l h n : ℕ} (hl : 0 < l) (hn : l ≤ n) (hn' : n ≤ h) (v : ℤ) :
    (floorDiv l h v : ℝ) * n ≤ v := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hh' : (0 : ℤ) < h := by exact_mod_cast hl.trans_le (hn.trans hn')
  suffices floorDiv l h v * (n : ℤ) ≤ v by exact_mod_cast this
  unfold floorDiv
  split
  · next hneg =>
      have hle := Int.ediv_mul_le v hl'.ne'
      have hsign : v / l ≤ (0 : ℤ) :=
        le_of_mul_le_mul_right (hle.trans (by simpa using hneg.le)) hl'
      exact (mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hn) hsign).trans hle
  · next hpos =>
      exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn')
        (Int.ediv_nonneg (le_of_not_gt hpos) hh'.le)).trans (Int.ediv_mul_le v hh'.ne')

theorem divide_contains {l h n : ℕ} (hl : 0 < l) (hn : l ≤ n) (hn' : n ≤ h) {r : ℝ}
    (hr : (a.lo : ℝ) ≤ (scale : ℝ) * r * n) (hr' : (scale : ℝ) * r * n ≤ a.hi) :
    (divide l h a).Contains ↑r := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hl.trans_le hn
  refine ⟨r, rfl, le_of_mul_le_mul_right ((floorDiv_le hl hn hn' _).trans hr) hn0,
    le_of_mul_le_mul_right (hr'.trans ?_) hn0⟩
  simpa [divide] using neg_le_neg (floorDiv_le hl hn hn' (-a.hi))

theorem Contains.divide {l h n : ℕ} (ha : a.Contains x) (hl : 0 < l) (hn : l ≤ n)
    (hn' : n ≤ h) {z : ℂ} (hz : n * z = 1) : (divide l h a).Contains (z*x) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hl.trans_le hn
  have he : z * (r : ℂ) = ↑(r/n) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, eq_div_iff (by exact_mod_cast hn0.ne')]
    linear_combination (r : ℂ) * hz
  rw [he]
  apply divide_contains hl hn hn'
  · rwa [← mul_div_assoc, div_mul_cancel₀ _ hn0.ne']
  · rwa [← mul_div_assoc, div_mul_cancel₀ _ hn0.ne']

private theorem corners {u v x y z : ℝ} (hx : u ≤ x) (hx' : x ≤ v) (ha : z ≤ u * y)
    (hb : z ≤ v * y) : z ≤ x*y := by
  rcases le_total 0 y with h | h
  · exact ha.trans (mul_le_mul_of_nonneg_right hx h)
  · exact hb.trans (mul_le_mul_of_nonpos_right hx' h)

theorem Contains.product (ha : a.Contains x) (hb : b.Contains y) :
    (a.product b).Contains (x * y) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  obtain ⟨s,rfl,hs,hs'⟩ := hb
  rw [← Complex.ofReal_mul]
  apply divide_contains scale_pos le_rfl le_rfl
  all_goals
    rw [show (scale : ℝ) * (r*s) * scale = scale*r * (scale*s) by ring]
    simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
  · apply corners hr hr'
    · apply min_le_of_left_le
      rw [mul_comm _ (_ * s)]
      apply corners hs hs'
      · rw [mul_comm _ (a.lo : ℝ)]; exact min_le_left ..
      · rw [mul_comm _ (a.lo : ℝ)]; exact min_le_right ..
    · apply min_le_of_right_le
      rw [mul_comm _ (_ * s)]
      apply corners hs hs'
      · rw [mul_comm _ (a.hi : ℝ)]; exact min_le_left ..
      · rw [mul_comm _ (a.hi : ℝ)]; exact min_le_right ..
  · rcases le_total 0 ((scale : ℝ)*s) with h | h
    · apply (mul_le_mul_of_nonneg_right hr' h).trans
      apply le_max_of_le_right
      rcases le_total 0 (a.hi : ℝ) with t | t
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hs' t)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hs t)
    · apply (mul_le_mul_of_nonpos_right hr h).trans
      apply le_max_of_le_left
      rcases le_total 0 (a.lo : ℝ) with t | t
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hs' t)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hs t)

theorem contains_sum (m : ℕ) (f : ℕ → Box) (g : Fin m → ℂ)
    (h : ∀ i : Fin m, (f i).Contains (g i)) : (sum m f).Contains (∑ i, g i) := by
  induction m with
  | zero => simpa [sum] using contains_zero
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i => g i.castSucc) (fun i => h i.castSucc)).add (h (Fin.last m))

theorem Contains.norm (ha : a.Contains x) : ‖x‖ ≤ a.magnitude / (scale : ℝ) := by
  obtain ⟨r,rfl,hr,hr'⟩ := ha
  rw [Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ (by exact_mod_cast scale_pos), mul_comm,
    ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) scale), ← abs_mul, abs_le]
  have h1 : -a.lo ≤ (a.magnitude : ℤ) := by unfold magnitude; omega
  have h2 : a.hi ≤ (a.magnitude : ℤ) := by unfold magnitude; omega
  exact ⟨le_trans (by exact_mod_cast neg_le.mpr h1) hr, hr'.trans (by exact_mod_cast h2)⟩

end Box

end Lieb.Tableau
