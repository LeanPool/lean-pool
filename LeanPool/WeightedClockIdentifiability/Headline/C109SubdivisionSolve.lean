/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionMatrix

/-! Forward and backward solves for the literal marked-edge subdivision,
including the forcing correction of the marked incidence column. -/

@[expose] public section

open Matrix C109SubdivisionMatrix
open C109IsolatedIncidence (δ)

namespace C109SubdivisionSolve

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A scalar forcing at the eliminated vertex adds this retained source. -/
noncomputable def correction (u v : H) (ε a z : ℝ) : H → ℝ :=
  fun i ↦ (δ u i + ε * a * δ v i) * z / (1 + ε * a)

/-- Literal forward block elimination with arbitrary external forcing.
When the inserted vertex is unforced, all retained equations are unchanged
after replacing the marked edge by its effective pair of rates. -/
theorem forward_elimination (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0) (x : H → ℝ) (z : ℝ) :
    subdivided S₀ u v ε a b *ᵥ
      Sum.elim x (fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z) =
    Sum.elim (effective S₀ u v ε a b *ᵥ x - correction u v ε a z) (fun _ ↦ z) := by
  rw [subdivided, Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
    change ((retained S₀ u v ε b) *ᵥ x) i +
      ((sends u v ε a) *ᵥ fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z) i =
      (effective S₀ u v ε a b *ᵥ x) i - correction u v ε a z i
    unfold retained effective
    rw [Matrix.add_mulVec, Matrix.add_mulVec]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_add_distrib, add_mul, Fintype.sum_unique]
    have hl (j : H) (k : ℝ) : (∑ l, k * δ j l * x l) = k * x j := by
      simp [δ, mul_ite, ite_mul]
    have hld (j : H) (k d : ℝ) :
        (∑ l, k * δ j l / d * x l) = k / d * x j := by
      simp [δ, mul_ite, ite_mul, ite_div]
    simp only [sends, Matrix.of_apply, correction, C109Subdivision.middle]
    rw [hld, hl]
    have hsum : (∑ j, (δ u i - δ v i) * (a * δ u j - b * δ v j) /
      (1 + ε * a) * x j) =
        ((δ u i - δ v i) * a / (1 + ε * a)) * x u -
          ((δ u i - δ v i) * b / (1 + ε * a)) * x v := by
      have he (j : H) :
          (δ u i - δ v i) * (a * δ u j - b * δ v j) / (1 + ε * a) * x j =
            ((δ u i - δ v i) * a * δ u j / (1 + ε * a)) * x j -
              ((δ u i - δ v i) * b * δ v j / (1 + ε * a)) * x j := by ring
      simp only [he, Finset.sum_sub_distrib, hld]
    rw [hsum]
    have hd' : 1 + a * ε ≠ 0 := by simpa only [mul_comm a ε] using hd
    field_simp [hε, hd, hd']
    ring
  | inr i =>
    cases i
    change ((receives u v ε b) *ᵥ x) () +
      ((transient ε a) *ᵥ fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z) () = z
    simp only [receives, transient, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_unique, neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [← add_mul, C109Subdivision.middle_equation _ _ _ _ _ _ hε hd]
    have h₁ : (∑ j, δ u j / ε * x j) = x u / ε := by
      simp [δ, div_eq_mul_inv, mul_comm]
    have h₂ : (∑ j, b * δ v j * x j) = b * x v := by simp [δ, mul_ite, ite_mul]
    rw [h₁, h₂]
    ring

omit [Fintype H] in
/-- The reduced source corresponding to the marked new incidence column
is the old endpoint difference divided by the transient determinant factor. -/
theorem marked_source (u v : H) (ε a : ℝ) (hd : 1 + ε * a ≠ 0) :
    (fun i ↦ δ v i + correction u v ε a (-1) i) =
      fun i ↦ (δ v i - δ u i) / (1 + ε * a) := by
  funext i
  unfold correction
  field_simp [hd]
  ring

/-- Exact marked or unmarked Green solve in the physical subdivided block. -/
theorem inverse_column (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ) (col : H → ℝ) (z : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0)
    (hn : IsUnit (subdivided S₀ u v ε a b).det)
    (he : IsUnit (effective S₀ u v ε a b).det) :
    let x := (effective S₀ u v ε a b)⁻¹ *ᵥ (col + correction u v ε a z)
    (subdivided S₀ u v ε a b)⁻¹ *ᵥ Sum.elim col (fun _ ↦ z) =
      Sum.elim x (fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z) := by
  let S := effective S₀ u v ε a b
  let x := S⁻¹ *ᵥ (col + correction u v ε a z)
  change _ = Sum.elim x (fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z)
  have hx : S *ᵥ x = col + correction u v ε a z := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ he, Matrix.one_mulVec]
  have h := forward_elimination S₀ u v ε a b hε hd x z
  change subdivided S₀ u v ε a b *ᵥ
    Sum.elim x (fun _ ↦ C109Subdivision.middle ε a b (x u) (x v) z) =
      Sum.elim (S *ᵥ x - correction u v ε a z) (fun _ ↦ z) at h
  rw [hx, add_sub_cancel_right] at h
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hn, Matrix.one_mulVec]

/-- The response of a retained rate row to the marked new incidence column
uses the divided old column, while an unmarked column is unchanged. -/
theorem marked_column_elimination (S₀ : Matrix H H ℝ) (u v : H) (ε a b : ℝ)
    (hε : ε ≠ 0) (hd : 1 + ε * a ≠ 0)
    (hn : IsUnit (subdivided S₀ u v ε a b).det)
    (he : IsUnit (effective S₀ u v ε a b).det) (i : H) :
    ((subdivided S₀ u v ε a b)⁻¹ *ᵥ Sum.elim (δ v) (fun _ ↦ -1)) (.inl i) =
      ((effective S₀ u v ε a b)⁻¹ *ᵥ (fun j ↦ (δ v j - δ u j) / (1 + ε * a))) i := by
  rw [inverse_column S₀ u v ε a b (δ v) (-1) hε hd hn he]
  have hsrc : δ v + correction u v ε a (-1) =
      fun j ↦ (δ v j - δ u j) / (1 + ε * a) := marked_source u v ε a hd
  simp only [Sum.elim_inl, hsrc]

end C109SubdivisionSolve

end
