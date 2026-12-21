/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentCode

/-! # Fraction arithmetic and outward rounding -/

public section

namespace Lieb.Tableau
namespace Machine.Frac

/-- Decodes the signed fraction as a real number. -/
@[expose] noncomputable def val (a : Frac) : ℝ := a.num / (a.den : ℝ)

@[simp] theorem val_ofPair (v : ℕ × ℕ) : (ofPair v).val = ratio v := by
  unfold ofPair
  split
  · simp [val, ratio]
  · next h =>
    have he : v.2 = 0 := Nat.eq_zero_of_not_pos h
    simp [val, ratio, he]

@[simp] theorem val_ofInt (z : ℤ) : (ofInt z).val = z := by simp [val, ofInt]

@[simp] theorem val_zero : (0 : Frac).val = 0 := by change (ofInt 0).val = _; simp
@[simp] theorem val_one : (1 : Frac).val = 1 := by change (ofInt 1).val = _; simp
@[simp] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Frac).val = ofNat(n) := by
  change (ofInt n).val = _
  rw [val_ofInt, Int.cast_natCast]
  rfl

@[simp] theorem val_neg (a : Frac) : (-a).val = -a.val := by
  change (neg a).val = _
  simp [neg, val, neg_div]

@[simp] theorem val_add (a b : Frac) : (a + b).val = a.val + b.val := by
  have ha := a.pos
  have hb := b.pos
  change (add a b).val = _
  simp only [val, add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

@[simp] theorem val_sub (a b : Frac) : (a - b).val = a.val - b.val := by
  change (a + -b).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul (a b : Frac) : (a * b).val = a.val * b.val := by
  change (mul a b).val = _
  simp only [val, mul, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

@[simp] theorem le_iff (a b : Frac) : a.le b = true ↔ a.val ≤ b.val := by
  rw [le, decide_eq_true_eq, val, val, div_le_div_iff₀ (Nat.cast_pos.mpr a.pos)
    (Nat.cast_pos.mpr b.pos)]
  exact_mod_cast Iff.rfl

@[simp] theorem val_lower (a b : Frac) : (a.lower b).val = min a.val b.val := by
  simp only [lower, le_iff]
  split
  · next h => exact (min_eq_left h).symm
  · next h => exact (min_eq_right (le_of_not_ge h)).symm

@[simp] theorem val_upper (a b : Frac) : (a.upper b).val = max a.val b.val := by
  simp only [upper, le_iff]
  split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

theorem floor_val (a : Frac) : (a.floor : ℝ) ≤ Box.scale * a.val := by
  have h : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.pos.ne'
  rw [val, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr a.pos)]
  exact_mod_cast Int.ediv_mul_le ((Box.scale : ℤ) * a.num) h

theorem box_contains {a b : Frac} {x : ℝ} (ha : a.val ≤ x) (hb : x ≤ b.val) :
    (box a b).Contains x := by
  refine ⟨x, rfl, (floor_val a).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)), ?_⟩
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
  simpa [box] using neg_le_neg (floor_val (-b))

end Machine.Frac

end Lieb.Tableau
