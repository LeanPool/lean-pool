/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise energy bound for the literal C173 drift

The drift in §2, Eq. (1), has an upper energy derivative bound after subtracting
an arbitrary additive forcing path. Positive site quartics absorb any real
quadratic matrix and field. The estimate feeds the nonexplosion argument.
-/

@[expose] public section

open scoped BigOperators

namespace C173.Pathwise

variable {ι : Type*} [Fintype ι]

private theorem two_mul_neg_le (a b k : ℝ) :
    -2 * a * (k * b) ≤ |k| * (a ^ 2 + b ^ 2) := by
  have hsq := sq_nonneg (|a| - |b|)
  have hprod : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith
  calc
    _ ≤ |-2 * a * (k * b)| := le_abs_self _
    _ = |k| * (2 * |a| * |b|) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

private theorem cubic_dissipation (x z g : ℝ) (hg : 0 ≤ g) :
    -2 * (x - z) * (g * x ^ 3) ≤ (g / 2) * z ^ 4 - (g / 2) * x ^ 4 := by
  have hprod : 0 ≤ (z - x) ^ 2 * ((z + x) ^ 2 + 2 * x ^ 2) := by positivity
  have hyoung : 4 * z * x ^ 3 ≤ 3 * x ^ 4 + z ^ 4 := by nlinarith only [hprod]
  nlinarith only [mul_le_mul_of_nonneg_left hyoung hg]

private theorem absorb_square (x a g : ℝ) (hg : 0 < g) :
    a * x ^ 2 - (g / 2) * x ^ 4 ≤ a ^ 2 / (2 * g) := by
  have hidentity : (g / 2) * x ^ 4 + a ^ 2 / (2 * g) - a * x ^ 2 =
      (g * x ^ 2 - a) ^ 2 / (2 * g) := by
    field_simp [hg.ne']
    ring
  have hnonneg := div_nonneg (sq_nonneg (g * x ^ 2 - a)) (by positivity : 0 ≤ 2 * g)
  linarith only [hidentity, hnonneg]

/-- The actual shifted energy derivative is bounded by the fourth powers of the forcing values.
The constant depends only on the drift parameters. -/
theorem shifted_drift_upper_bound (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 < g i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : ι → ℝ,
      2 * (∑ i, (x i - z i) * drift K g h x i) ≤ C * (1 + ∑ i, z i ^ 4) := by
  let massK : ℝ := ∑ i, ∑ j, |K i j|
  let massH : ℝ := ∑ i, |h i|
  let massG : ℝ := ∑ i, g i / 2
  have hmassK : 0 ≤ massK := by dsimp [massK]; positivity
  have hmassH : 0 ≤ massH := by dsimp [massH]; positivity
  have hmassG : 0 ≤ massG :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hg i).le (by norm_num)
  let a := 3 * massK + 2 * massH
  let b := 2 * massK + 2 * massH
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let remainder : ℝ := ∑ i, a ^ 2 / (2 * g i)
  have hremainder : 0 ≤ remainder :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hg i).le)
  let baseline := massH + remainder + b * (Fintype.card ι : ℝ)
  let coefficient := massG + b
  have hbaseline : 0 ≤ baseline := by dsimp [baseline]; positivity
  have hcoefficient : 0 ≤ coefficient := add_nonneg hmassG hb
  refine ⟨baseline + coefficient, add_nonneg hbaseline hcoefficient, fun x z ↦ ?_⟩
  let X₂ : ℝ := ∑ i, x i ^ 2
  let Z₂ : ℝ := ∑ i, z i ^ 2
  let Z₄ : ℝ := ∑ i, z i ^ 4
  have hz₄ : 0 ≤ Z₄ := by dsimp [Z₄]; positivity
  have hx (i : ι) : x i ^ 2 ≤ X₂ :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have hz (i : ι) : z i ^ 2 ≤ Z₂ :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  have hzquad : Z₂ ≤ (Fintype.card ι : ℝ) + Z₄ := by
    dsimp [Z₂, Z₄]
    calc
      _ ≤ ∑ i, (1 + z i ^ 4) := by
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (z i ^ 2 - 1 / 2)]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hK : (∑ i, -2 * (x i - z i) * (∑ j, K i j * x j)) ≤ massK * (3 * X₂ + 2 * Z₂) := by
    calc
      _ = ∑ i, ∑ j, -2 * (x i - z i) * (K i j * x j) := by simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, |K i j| * (3 * X₂ + 2 * Z₂) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine (two_mul_neg_le (x i - z i) (x j) (K i j)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith only [sq_nonneg (x i + z i), hx i, hx j, hz i]
      _ = _ := by simp only [massK, Finset.sum_mul]
  have hH : (∑ i, -2 * (x i - z i) * h i) ≤ massH * (2 * X₂ + 2 * Z₂ + 1) := by
    calc
      _ ≤ ∑ i, |h i| * (2 * X₂ + 2 * Z₂ + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := two_mul_neg_le (x i - z i) 1 (h i)
        simp only [mul_one, one_pow] at hi
        refine hi.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        nlinarith only [sq_nonneg (x i + z i), hx i, hz i]
      _ = _ := by simp only [massH, Finset.sum_mul]
  have hG : (∑ i, -2 * (x i - z i) * (g i * x i ^ 3)) ≤
      massG * Z₄ - ∑ i, (g i / 2) * x i ^ 4 := by
    simp only [massG, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (cubic_dissipation (x i) (z i) (g i) (hg i).le).trans ?_
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hg i).le (by norm_num))
    exact Finset.single_le_sum (fun j _ ↦ by positivity : ∀ j ∈ Finset.univ, 0 ≤ z j ^ 4)
      (Finset.mem_univ i)
  have h_absorb : a * X₂ - (∑ i, (g i / 2) * x i ^ 4) ≤ remainder := by
    simp only [X₂, Finset.mul_sum, ← Finset.sum_sub_distrib, remainder]
    exact Finset.sum_le_sum fun i _ ↦ absorb_square (x i) a (g i) (hg i)
  have hsplit : 2 * (∑ i, (x i - z i) * drift K g h x i) =
      (∑ i, -2 * (x i - z i) * (∑ j, K i j * x j)) +
      (∑ i, -2 * (x i - z i) * (g i * x i ^ 3)) + (∑ i, -2 * (x i - z i) * h i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold drift; ring
  have hlinear := mul_le_mul_of_nonneg_left hzquad hb
  calc
    _ ≤ baseline + coefficient * Z₄ := by
      rw [hsplit]
      dsimp [baseline, coefficient, a, b] at *
      nlinarith only [hK, hH, hG, h_absorb, hlinear]
    _ ≤ (baseline + coefficient) * (1 + Z₄) := by
      nlinarith only [mul_nonneg hbaseline hz₄, hcoefficient]

/-- For `x = y + z`, the exact derivative of the shifted squared radius obeys the same bound. -/
theorem shifted_energy_derivative_bound (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 < g i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y z : ℝ → ι → ℝ) (t : ℝ),
      (∀ i, HasDerivAt (fun s ↦ y s i) (drift K g h (y t + z t) i) t) →
      ∃ energyDerivative : ℝ,
        HasDerivAt (fun s ↦ ∑ i, y s i ^ 2) energyDerivative t ∧
          energyDerivative ≤ C * (1 + ∑ i, z t i ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := shifted_drift_upper_bound K g h hg
  refine ⟨C, hC, fun y z t hy ↦ ⟨2 * ∑ i, y t i * drift K g h (y t + z t) i, ?_, ?_⟩⟩
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hy i).pow 2)
    convert hsum using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simpa only [Pi.add_apply, add_sub_cancel_right] using hbound (y t + z t) (z t)

end C173.Pathwise
