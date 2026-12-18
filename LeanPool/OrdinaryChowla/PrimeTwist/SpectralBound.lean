/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.SpectralCount

/-!
# Bounding the spectral side of the edge count

The secondary term uses the mean square on the difference grid.
The principal term uses the elementary sum of a quadratic tail.
Its multiplicity is the number of characters killed by the given power.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {Y M E : ℝ} {m : ℕ}

/-- Number of Dirichlet characters mod \(b\) whose \(d\)-th power is principal. -/
def rootCount (b d : ℕ) : ℕ :=
  Nat.card {χ : DirichletCharacter ℂ b // χ ^ d = 1}

theorem rootCount_eq_filter (b d : ℕ) [NeZero b] :
    rootCount b d = ((univ : Finset (DirichletCharacter ℂ b)).filter (fun χ => χ ^ d =
      1)).card := by
  rw [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Prime polynomial estimate required on a finite grid. -/
def PrimeBound (b m : ℕ) [NeZero b] (P : Finset ℕ) (E : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ b) (z : ℕ × ℕ), z ∈ grid m →
    ‖primeSum P χ (time z)‖ ≤
      (if χ = 1 then 96 * (P.card : ℝ) / (1 + |time z|) else 0) + E

/-- Coefficient of the quadratic tail. -/
def principalCoeff (P : Finset ℕ) (d : ℕ) (χ : DirichletCharacter ℂ b) : ℝ :=
  if χ ^ d = 1 then 18432 * (P.card : ℝ) ^ 2 else 0

theorem principalCoeff_nonneg (P : Finset ℕ) (d : ℕ) (χ : DirichletCharacter ℂ b) :
    0 ≤ principalCoeff P d χ := by unfold principalCoeff; split <;> positivity

theorem principalCoeff_sum (b : ℕ) [NeZero b] (P : Finset ℕ) (d : ℕ) :
    ∑ χ : DirichletCharacter ℂ b, principalCoeff P d χ =
      (rootCount b d : ℝ) * (18432 * (P.card : ℝ) ^ 2) := by
  simp only [principalCoeff, rootCount_eq_filter, ← sum_filter, sum_const, nsmul_eq_mul]

theorem PrimeBound.squared (h : PrimeBound b m P E) (χ : DirichletCharacter ℂ b)
    (d : ℕ) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
      2 * E ^ 2 + principalCoeff P d χ * tailWeight (time z) := by
  have hbase := h (χ ^ d)⁻¹ z hz
  refine (pow_le_pow_left₀ (norm_nonneg _) hbase 2).trans ?_
  by_cases hχ : χ ^ d = 1
  · simp only [inv_eq_one, hχ, ite_true, principalCoeff, tailWeight]
    calc
      _ ≤ 2 * E ^ 2 + 2 * (96 * (P.card : ℝ) / (1 + |time z|)) ^ 2 := by
        nlinarith [sq_nonneg (E - 96 * (P.card : ℝ) / (1 + |time z|))]
      _ = _ := by rw [div_pow]; ring
  · simp only [inv_eq_one, hχ, ite_false, principalCoeff, zero_add, zero_mul, add_zero]
    nlinarith [sq_nonneg E]

theorem character_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) (h : PrimeBound b m P E)
    (χ : DirichletCharacter ℂ b) :
    ∑ z ∈ grid m, ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
      ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
        2 * E ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card)) +
        principalCoeff P d χ * ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  have hc := principalCoeff_nonneg P d χ
  have hw : ∀ i ∈ S, ‖(χ ∘ a) i‖ ≤ 1 := fun _ _ => χ.norm_le_one _
  have hv : ∀ j ∈ T, ‖(χ ∘ c) j‖ ≤ 1 := fun _ _ => χ.norm_le_one _
  let F := fun z => ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖
  have hF : ∀ z, F z ≤ (S.card : ℝ) * T.card := fun z =>
    mul_le_mul (norm_series_le hw _ _) (norm_series_le hv _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ grid m, (2 * E ^ 2 * F z +
        principalCoeff P d χ * (((S.card : ℝ) * T.card) * tailWeight (time z))) := by
      refine sum_le_sum fun z hz => ?_
      refine (mul_le_mul_of_nonneg_left (h.squared χ d hz) (by positivity)).trans ?_
      rw [mul_add, mul_comm _ (2 * E ^ 2), mul_left_comm _ (principalCoeff P d χ)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF z) (tailWeight_nonneg _)) hc)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (mean_product hY hm hS hT hw hv) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity)) hc)

theorem spectrum_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) (h : PrimeBound b m P E) :
    ∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
        ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
          ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
      b.totient * (2 * E ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) *
          Real.sqrt ((S.card : ℝ) * T.card))) +
      ((rootCount b d : ℝ) * (18432 * (P.card : ℝ) ^ 2)) *
        ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  refine (sum_le_sum fun χ _ => character_bound hY hm hS hT a c d h χ).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, ErdosGRH.card_dirichletCharacter, nsmul_eq_mul,
    ← sum_mul, principalCoeff_sum]

end Chowla.PrimeTwist.Spectrum
