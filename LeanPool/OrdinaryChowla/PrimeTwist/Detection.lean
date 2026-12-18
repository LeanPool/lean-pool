/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Shifted

/-!
# Simultaneous phase detection estimate

An edge is retained if its logarithmic displacement belongs to a short
interval and each auxiliary phase is close to one. The main term is
reduced by the number of auxiliary frequencies. The error term is
uniform in that number.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B θ : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

/-- Conditions on the tested edges, including membership in both vertex sets. -/
structure Detected (E : Finset ((ι × ℕ) × (κ × ℕ))) (S : Finset ι) (T : Finset κ)
    (P : Finset ℕ) (m : ℕ) (L : Finset γ) (θ : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) : Prop where
  sub : E ⊆ (S ×ˢ P) ×ˢ (T ×ˢ P)
  near : ∀ e ∈ E, (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - θ| ≤ 64
  phase : ∀ e ∈ E, ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k e.1 e.2).re

/-- Estimate for one ordered pair of the auxiliary frequencies. -/
theorem grid_pair_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) {k l : γ} (hk : k ∈ L) (hl : l ∈ L) :
    ∑ z ∈ grid m,
      ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
      ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
        2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card)) +
        diagCoeff P k l * ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  have hc := diagCoeff_nonneg P k l
  have hv' : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1 :=
    fun i hi => diffWeight_norm (hv k hk i hi) (hv l hl i hi)
  have hw' : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1 :=
    fun j hj => diffWeight_norm (hw k hk j hj) (hw l hl j hj)
  let F := fun z => ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
    ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖
  have hF : ∀ z, F z ≤ (S.card : ℝ) * T.card := fun z =>
    mul_le_mul (norm_series_le hv' _ _) (norm_series_le hw' _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ grid m, (2 * B ^ 2 * F z +
        diagCoeff P k l * (((S.card : ℝ) * T.card) * tailWeight (time z))) := by
      refine sum_le_sum fun z hz => ?_
      refine (mul_le_mul_of_nonneg_left (h k hk l hl z hz) (by positivity)).trans ?_
      rw [mul_add, mul_comm _ (2 * B ^ 2), mul_left_comm _ (diagCoeff P k l)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF z) (tailWeight_nonneg _)) hc)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (shifted_product hY hm hS hT u k l hv' hw') (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity)) hc)

theorem sum_diagCoeff (L : Finset γ) (P : Finset ℕ) (A D : ℝ) :
    ∑ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) ^ 2 * A + (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) * D := by
  classical
  have h : ∀ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) * A + 18432 * (P.card : ℝ) ^ 2 * D := by
    intro k hk
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    simp [diagCoeff, hk]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  ring

theorem detected_raw (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) * ((m : ℝ) ^ 2 * (L.card : ℝ) ^ 2) ≤
      16 * ((L.card : ℝ) ^ 2 *
        (2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card))) +
        (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) *
          ((S.card : ℝ) * T.card * (131072 * (m : ℝ)))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ 16 * ∑ e ∈ E, testKernel m L θ x y u v w e.1 e.2 := by
      rw [mul_sum]
      exact sum_le_sum fun e he => testKernel_large (hE.near e he) (hE.phase e he)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (sum_le_sum_of_subset_of_nonneg hE.sub
        (fun _ _ _ => testKernel_nonneg _ _ _ _ _ _ _ _ _ _)).trans ?_
      refine (testKernel_sum_le hP m L θ S T x y u v w).trans ?_
      rw [← sum_diagCoeff]
      exact sum_le_sum fun k hk => sum_le_sum fun l hl => grid_pair_bound hY hm hS hT hv hw h hk hl

/-- Absolute constant multiplying the error in the detection estimate. -/
def detectionError : ℝ := 16 * 2 * 600000 ^ 2 * 5121 ^ 2 * 4

/-- Absolute constant in the main term of the detection estimate. -/
def detectionMain : ℝ := 16 * 18432 * 131072

theorem detected_count (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hN : 0 < (P.card : ℝ)) (hL : L.Nonempty)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)))
    (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) / (P.card : ℝ) ^ 2 ≤
      detectionError * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hL₀ : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
  have hsq : (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      (600000 : ℝ) ^ 2 * (P.card : ℝ) ^ 2 * (P.card : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le, mul_assoc, ← Real.rpow_two (P.card : ℝ),
      ← Real.rpow_add hN]
    congr 2
    norm_num
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 by positivity)]
  refine (detected_raw hY hm hS hT hP hv hw h hE).trans (le_of_eq ?_)
  rw [hsq]
  unfold detectionError detectionMain
  field_simp

end Chowla.PrimeTwist.Spectrum
