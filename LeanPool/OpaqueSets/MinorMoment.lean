/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The squared minor of a random two-frame

The squared determinant for any chosen coordinate pair has mean
`1 / choose n 2` when the columns are orthonormal almost surely and the
off-diagonal squared minors have a common expectation. The distribution
need not be specified. For a Haar frame, the common-expectation hypothesis
comes from invariance under coordinate permutations.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace OpaqueSets

/-- Twice the squared area of the parallelogram is the sum of squares of
the coordinate minors over all ordered pairs, including zero diagonal terms. -/
theorem minor_square_sum {I : Type*} [Fintype I] (u v : I → ℝ) :
    (∑ i, ∑ j, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i, (u i) ^ 2) * (∑ i, (v i) ^ 2) - (∑ i, u i * v i) ^ 2) := by
  classical
  calc
    _ = ∑ i, ∑ j, ((u i) ^ 2 * (v j) ^ 2 + (v i) ^ 2 * (u j) ^ 2 -
        (2 * (u i * v i)) * (u j * v j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

private theorem twice_choose_two_real (m : ℕ) :
    2 * ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    nlinarith

/-- Integrating the finite-dimensional minor identity determines the moment of
a single coordinate pair. The symmetry assumption only identifies the moments
of distinct coordinate pairs; it does not specify their value. -/
theorem frame_minor_second_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u v : Ω → I → ℝ)
    (i₀ j₀ : I) (hpair : i₀ ≠ j₀)
    (hframe : ∀ᵐ x ∂μ, (∑ i, (u x i) ^ 2) = 1 ∧
      (∑ i, (v x i) ^ 2) = 1 ∧ (∑ i, u x i * v x i) = 0)
    (hint : ∀ i j, Integrable (fun x => (u x i * v x j - u x j * v x i) ^ 2) μ)
    (hsym : ∀ i j a b : I, i ≠ j → a ≠ b →
      (∫ x, (u x i * v x j - u x j * v x i) ^ 2 ∂μ) =
        ∫ x, (u x a * v x b - u x b * v x a) ^ 2 ∂μ) :
    ((Fintype.card I).choose 2 : ℝ) *
      (∫ x, (u x i₀ * v x j₀ - u x j₀ * v x i₀) ^ 2 ∂μ) = 1 := by
  classical
  let f (i j : I) (x : Ω) : ℝ := (u x i * v x j - u x j * v x i) ^ 2
  let c : ℝ := ∫ x, f i₀ j₀ x ∂μ
  have hsum : (∑ i, ∑ j, ∫ x, f i j x ∂μ) = 2 := calc
    _ = ∑ i, ∫ x, ∑ j, f i j x ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum Finset.univ (fun j _ => hint i j)).symm
    _ = ∫ x, ∑ i, ∑ j, f i j x ∂μ := by
      refine (integral_finsetSum Finset.univ ?_).symm
      intro i _
      exact integrable_finsetSum Finset.univ (fun j _ => hint i j)
    _ = ∫ _, (2 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hframe] with x hx
      change (∑ i, ∑ j, (u x i * v x j - u x j * v x i) ^ 2) = 2
      rw [minor_square_sum, hx.1, hx.2.1, hx.2.2]
      norm_num
    _ = 2 := by simp
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have rows (i : I) : (∑ j, ∫ x, f i j x ∂μ) = ((Fintype.card I : ℝ) - 1) * c := by
    calc
      _ = (∑ j ∈ Finset.univ.erase i, ∫ x, f i j x ∂μ) + ∫ x, f i i x ∂μ :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ = (∑ _j ∈ Finset.univ.erase i, c) + 0 := by
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          exact hsym i j i₀ j₀ (Finset.ne_of_mem_erase hj).symm hpair
        · simp [f]
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_sub hcard]
  have hop : (Fintype.card I : ℝ) * (((Fintype.card I : ℝ) - 1) * c) = 2 := by
    simpa only [rows, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  change ((Fintype.card I).choose 2 : ℝ) * c = 1
  have hresult : 2 * (((Fintype.card I).choose 2 : ℝ) * c) = 2 := by
    rw [← mul_assoc, twice_choose_two_real, mul_assoc, hop]
  linarith only [hresult]

end OpaqueSets
