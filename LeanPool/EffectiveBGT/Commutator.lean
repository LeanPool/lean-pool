/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Spectral

/-! # Commutator in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Spectral
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix that sends the standard basis vector at `y` to the one at `σ y`. -/
def shift (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

theorem shift_diff (σ : Equiv.Perm ι) (T : Matrix ι ι ℝ) :
    mass (shift σ * T - T * shift σ) =
      ∑ x, ∑ y, (T x y - T (σ x) (σ y)) ^ 2 := by
  unfold mass
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [shift, Matrix.mul_apply]

private theorem scalar (a b c d x y : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (same : a ≠ 0 → d ≠ 0 → x = y) :
    (b * x * d - a * y * c) ^ 2 ≤ 2 * ((b - a) ^ 2 * x ^ 2 + (d - c) ^ 2 * y ^ 2) := by
  have cut : a * x * d = a * y * d := by
    by_cases h : a = 0
    · simp [h]
    by_cases k : d = 0
    · simp [k]
    rw [same h k]
  have decomp : b * x * d - a * y * c = (b - a) * x * d + (d - c) * y * a := by linarith
  have small : ∀ r u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → (r * u) ^ 2 ≤ r ^ 2 := by
    intro r u hu
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hu.1, hu.2])
  rw [decomp]
  have l := small ((b - a) * x) d hd
  have r := small ((d - c) * y) a ha
  rw [mul_pow (b - a)] at l
  rw [mul_pow (d - c)] at r
  nlinarith [sq_nonneg ((b - a) * x * d - (d - c) * y * a)]

/-- Only mixed active indices require invariance. -/
theorem commutator (J : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (u : ι → ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (sym : ∀ x y, J x y = J y x)
    (same : ∀ i j, u (σ i) ≠ 0 → u j ≠ 0 → J i j = J (σ i) (σ j))
    (b : ℝ) (row : ∀ i, ∑ j, J i j ^ 2 ≤ b) :
    let T := Matrix.of (fun i j => u i * J i j * u j)
    mass (shift σ * T - T * shift σ) ≤ 4 * ((∑ i, (u i - u (σ i)) ^ 2) * b) := by
  let w := fun i => (u i - u (σ i)) ^ 2
  have block (f : ι → ι) (hf : ∀ i, ∑ j, J (f i) (f j) ^ 2 ≤ b) :
      ∑ i, ∑ j, w i * J (f i) (f j) ^ 2 ≤ (∑ i, w i) * b := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)
  have left := block id row
  have right := block σ (fun i => by
    rw [Equiv.sum_comp σ (fun j => J (σ i) j ^ 2)]
    exact row _)
  have swap : (∑ i, ∑ j, w j * J (σ i) (σ j) ^ 2) =
      ∑ i, ∑ j, w i * J (σ i) (σ j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym (σ j)]
  dsimp only
  rw [shift_diff]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (w i * J i j ^ 2 + w j * J (σ i) (σ j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        scalar _ _ _ _ _ _ (hu (σ i)) (hu j) (same i j)
    _ = 2 * ((∑ i, ∑ j, w i * J i j ^ 2) + (∑ i, ∑ j, w i * J (σ i) (σ j) ^ 2)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, swap]
    _ ≤ _ := by
      change _ ≤ 4 * ((∑ i, w i) * b)
      simp only [id] at left
      linarith
end BGT.Spectral
