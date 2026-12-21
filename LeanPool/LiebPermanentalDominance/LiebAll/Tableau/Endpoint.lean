/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentProof

/-!
# Star-polynomial endpoint computation for larger widths

At and above the threshold two, the upper chord needs the value of
each polynomial at the far endpoint. The signed integer recurrence
computes its numerator over the corresponding power of the denominator.
-/

public section

namespace Lieb.Tableau
namespace Machine

namespace Frac

/-- The integer numerator sequence for the upper endpoint recurrence. -/
@[expose] def numer (b : Frac) : ℕ → ℤ
  | 0 => 1
  | 1 => b.num
  | j+2 => b.num * numer b (j+1) - b.den^2 * numer b j

/-- The rational endpoint bound at the given moment index. -/
@[expose] def endpoint (b : Frac) (j : ℕ) : Frac :=
  ⟨numer b j, b.den^j, pow_pos b.pos _⟩

theorem val_endpoint (b : Frac) (j : ℕ) : (endpoint b j).val = starValue b.val j := by
  have hden := b.pos
  induction j using Nat.twoStepInduction with
  | zero => simp [endpoint, numer, val, starValue]
  | one => simp [endpoint, numer, val, starValue]
  | more j ih ih' =>
    rw [starValue, ← ih, ← ih']
    simp only [endpoint, val, numer, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_pow, Nat.cast_mul, pow_succ]
    field_simp

/-- The reciprocal on positive fractions, constructed by exchanging numerator and denominator. -/
@[expose] def recip (a : Frac) := ofPair (a.den, a.num.toNat)

theorem val_recip {a : Frac} (h : 0 < a.val) : a.recip.val = a.val⁻¹ := by
  have ha : 0 < a.num := by
    exact_mod_cast (div_pos_iff_of_pos_right (Nat.cast_pos.mpr a.pos : (0 : ℝ) < a.den)).mp h
  rw [recip, val_ofPair, ratio, val, inv_div]
  change (a.den : ℝ) / a.num.toNat = _
  rw [← Int.cast_natCast a.num.toNat, Int.toNat_of_nonneg ha.le]

end Frac

namespace Data

open Frac

/-- The larger of two and the input support limit. -/
@[expose] def edge (d : Data) := upper 2 (ofPair d.a)

/-- The rational slope bound for the moment comparison at index j. -/
@[expose] def slopeAt (d : Data) (j : ℕ) : Frac :=
  let b := d.edge
  upper (ofPair ((j+1)^2, 4*(j+2))) ((b.endpoint j - 1) * b.recip * b.recip)

theorem edge_ge (d : Data) : 2 ≤ d.edge.val := by
  simp [edge]

theorem edge_ge_a (d : Data) : ratio d.a ≤ d.edge.val := by
  simp [edge]

theorem slopeAt_lower (d : Data) (j : ℕ) :
    (j+1 : ℝ)^2 ≤ 4 * (d.slopeAt j).val * (j+1+1) := by
  have h : ((j+1 : ℝ)^2 / (4*(j+2))) ≤ (d.slopeAt j).val := by
    rw [slopeAt, val_upper, val_ofPair]
    apply le_max_of_le_left
    simp [ratio]
  rw [div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem slopeAt_nonneg (d : Data) (j : ℕ) : 0 ≤ (d.slopeAt j).val := by
  rw [slopeAt, val_upper, val_ofPair]
  apply le_max_of_le_left
  unfold ratio
  positivity

theorem slopeAt_endpoint (d : Data) (j : ℕ) :
    starValue d.edge.val j ≤ 1 + (d.slopeAt j).val * d.edge.val ^ 2 := by
  have hb : 0 < d.edge.val := lt_of_lt_of_le (by norm_num) d.edge_ge
  have h : (starValue d.edge.val j - 1) * d.edge.val⁻¹ * d.edge.val⁻¹ ≤ (d.slopeAt j).val := by
    rw [slopeAt, val_upper, val_mul, val_mul, val_sub, val_endpoint, val_one, val_recip hb]
    exact le_max_right ..
  rw [mul_assoc (_ - _), ← pow_two, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem Bounds.endpoint_tail {n j : ℕ} {d : Data} {p : Nat.Partition (n + 1)} {z : ℝ}
    (hb : d.Bounds p z) (hj : 2 ≤ j) :
    |starMean p z (fun x => starValue x j)| ≤ 1 + (d.slopeAt j).val * d.second.val :=
  starMean_abs_le_general hj hb.support d.edge_ge_a (d.slopeAt_nonneg j)
    (d.slopeAt_lower j) (d.slopeAt_endpoint j) hb.sq

end Data
end Machine

end Lieb.Tableau
