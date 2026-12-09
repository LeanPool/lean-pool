/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.AnchorsAux1

/-!
Lemma 3.2 (Sparse anchors), part 2: plane geometry.

* `eq_of_dist_eq_of_sgn_eq`: a point is determined by its distances to two distinct points
  and the side of the directed line through them on which it lies;
* `iso x y x' y'`: the direct isometry taking `(x, y)` to `(x', y')`, and `iso_maps`: it takes
  `z` to `z'` whenever `z`, `z'` have the same distances to `x, y` and `x', y'` and lie on the
  same side of the directed lines `x → y` and `x' → y'`.
-/

@[expose] public section

open Finset

namespace RareDistances.AnchorsAux

open scoped Real

/-! ### Signs -/

open scoped Classical in
/-- The sign of a real number, as an element of `Fin 3`. -/
noncomputable def sgn (r : ℝ) : Fin 3 := if 0 < r then 2 else if r < 0 then 0 else 1

open scoped Classical in
theorem sgn_eq_two_iff {r : ℝ} : sgn r = 2 ↔ 0 < r := by
  unfold sgn
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

open scoped Classical in
theorem sgn_eq_zero_iff {r : ℝ} : sgn r = 0 ↔ r < 0 := by
  unfold sgn
  split_ifs with h1 h2
  · simp only [Fin.reduceEq, false_iff, not_lt]
    exact h1.le
  · simp [h2]
  · simp [h2]

open scoped Classical in
/-- Two real numbers with the same sign and the same square are equal. -/
theorem eq_of_sgn_eq_of_sq_eq {a b : ℝ} (h : sgn a = sgn b) (h2 : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · have h4 : sgn a = 2 := sgn_eq_two_iff.2 (by linarith)
      have h5 : sgn b = 0 := sgn_eq_zero_iff.2 hb
      rw [h4, h5] at h
      exact absurd h (by decide)
    · rw [h3, hb, neg_zero]
    · have h4 : sgn a = 0 := sgn_eq_zero_iff.2 (by linarith)
      have h5 : sgn b = 2 := sgn_eq_two_iff.2 hb
      rw [h4, h5] at h
      exact absurd h (by decide)

/-! ### A point is determined by two distances and a side -/

open scoped Classical in
theorem cross_mul_mul (a p q : ℂ) : cross (a * p) (a * q) = ‖a‖ ^ 2 * cross p q := by
  rw [norm_sq_eq]
  simp only [cross, Complex.mul_re, Complex.mul_im]
  ring

open scoped Classical in
/-- A point `w` is determined by its distances to two distinct points `P`, `Q` and the side
of the directed line from `P` to `Q` on which it lies. -/
theorem eq_of_dist_eq_of_sgn_eq {P Q w z : ℂ} (hPQ : P ≠ Q) (h1 : dist w P = dist z P)
    (h2 : dist w Q = dist z Q)
    (h3 : sgn (cross (Q - P) (w - P)) = sgn (cross (Q - P) (z - P))) : w = z := by
  have e1 := congrArg (· ^ 2) h1
  have e2 := congrArg (· ^ 2) h2
  simp only [dist_sq_eq] at e1 e2
  obtain ⟨c, hc⟩ : ∃ c, c = Q.re - P.re := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Q.im - P.im := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1, w1 = w.re - P.re := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2, w2 = w.im - P.im := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1, z1 = z.re - P.re := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z2, z2 = z.im - P.im := ⟨_, rfl⟩
  have hcd : c ^ 2 + d ^ 2 ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    exact hPQ (Complex.ext (by linarith) (by linarith))
  have f1 : w1 ^ 2 + w2 ^ 2 = z1 ^ 2 + z2 ^ 2 := by
    rw [hw1, hw2, hz1, hz2]
    exact e1
  have f2 : (w1 - c) ^ 2 + (w2 - d) ^ 2 = (z1 - c) ^ 2 + (z2 - d) ^ 2 := by
    rw [hw1, hw2, hz1, hz2, hc, hd]
    linear_combination e2
  have L : c * w1 + d * w2 = c * z1 + d * z2 := by linear_combination (f1 - f2) / 2
  have q : (c * w2 - d * w1) ^ 2 = (c * z2 - d * z1) ^ 2 := by
    linear_combination (c ^ 2 + d ^ 2) * f1 - (c * w1 + d * w2 + c * z1 + d * z2) * L
  have hcw : cross (Q - P) (w - P) = c * w2 - d * w1 := by
    simp only [cross, Complex.sub_re, Complex.sub_im, hc, hd, hw1, hw2]
  have hcz : cross (Q - P) (z - P) = c * z2 - d * z1 := by
    simp only [cross, Complex.sub_re, Complex.sub_im, hc, hd, hz1, hz2]
  rw [hcw, hcz] at h3
  have q' := eq_of_sgn_eq_of_sq_eq h3 q
  have hx : (c ^ 2 + d ^ 2) * (w1 - z1) = 0 := by linear_combination c * L - d * q'
  have hy : (c ^ 2 + d ^ 2) * (w2 - z2) = 0 := by linear_combination d * L + c * q'
  have hx' := (mul_eq_zero.1 hx).resolve_left hcd
  have hy' := (mul_eq_zero.1 hy).resolve_left hcd
  exact Complex.ext (by linarith) (by linarith)

/-! ### The direct isometry taking one pair to another -/

open scoped Classical in
/-- The direct isometry `z ↦ a * z + b` taking `(x, y)` to `(x', y')` (when
`dist x y = dist x' y' ≠ 0`), as the pair `(a, b)`. -/
noncomputable def iso (x y x' y' : ℂ) : ℂ × ℂ :=
  ((y' - x') / (y - x), x' - (y' - x') / (y - x) * x)

open scoped Classical in
theorem iso_norm {x y x' y' : ℂ} {s : ℝ} (hs : 0 < s) (h : dist x y = s) (h' : dist x' y' = s) :
    ‖(iso x y x' y').1‖ = 1 := by
  unfold iso
  rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, dist_comm y' x', dist_comm y x, h, h']
  exact div_self hs.ne'

open scoped Classical in
theorem iso_apply (x y x' y' z : ℂ) :
    (iso x y x' y').1 * z + (iso x y x' y').2 = x' + (iso x y x' y').1 * (z - x) := by
  unfold iso
  ring

open scoped Classical in
theorem iso_apply_fst (x y x' y' : ℂ) : (iso x y x' y').1 * x + (iso x y x' y').2 = x' := by
  rw [iso_apply, sub_self, mul_zero, add_zero]

open scoped Classical in
theorem iso_apply_snd {x y : ℂ} (x' y' : ℂ) (hxy : x ≠ y) :
    (iso x y x' y').1 * y + (iso x y x' y').2 = y' := by
  rw [iso_apply]
  unfold iso
  have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  field_simp
  ring

open scoped Classical in
theorem dist_mul_add {a : ℂ} (ha : ‖a‖ = 1) (b z w : ℂ) :
    dist (a * z + b) (a * w + b) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  have : a * z + b - (a * w + b) = a * (z - w) := by ring
  rw [this, norm_mul, ha, one_mul]

open scoped Classical in
/-- The direct isometry taking `(x, y)` to `(x', y')` takes `z` to `z'`, if `z` and `z'` are
at the same distances from `x, y` and `x', y'` and on the same side of the directed lines
`x → y` and `x' → y'`. -/
theorem iso_maps {x y x' y' z z' : ℂ} {s : ℝ} (hs : 0 < s) (h : dist x y = s)
    (h' : dist x' y' = s) (h1 : dist x z = dist x' z') (h2 : dist y z = dist y' z')
    (h3 : sgn (cross (y - x) (z - x)) = sgn (cross (y' - x') (z' - x'))) :
    (iso x y x' y').1 * z + (iso x y x' y').2 = z' := by
  have ha := iso_norm hs h h'
  have hxy : x ≠ y := by
    intro e
    rw [e, dist_self] at h
    exact hs.ne h
  have hxy' : x' ≠ y' := by
    intro e
    rw [e, dist_self] at h'
    exact hs.ne h'
  have hx := iso_apply_fst x y x' y'
  have hy := iso_apply_snd x' y' hxy
  set a := (iso x y x' y').1 with ha_def
  set b := (iso x y x' y').2 with hb_def
  apply eq_of_dist_eq_of_sgn_eq hxy'
  · rw [dist_comm _ x', dist_comm _ x', ← h1]
    nth_rewrite 1 [← hx]
    exact dist_mul_add ha b x z
  · rw [dist_comm _ y', dist_comm _ y', ← h2]
    nth_rewrite 1 [← hy]
    exact dist_mul_add ha b y z
  · rw [← h3]
    have e1 : y' - x' = a * (y - x) := by rw [← hx, ← hy]; ring
    have e2 : a * z + b - x' = a * (z - x) := by
      rw [← hx]
      ring
    rw [e2, e1, cross_mul_mul, ha, one_pow, one_mul]

end RareDistances.AnchorsAux
