/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.AveragedLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Translation errors for averages over lattice boxes

A translated box is contained in a larger concentric box, whose additional sites bound the
averaging error.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem card_vertexBox (n : ℕ) : (vertexBox n).card = (2 * n + 1) ^ 2 := by
  have he : (n : ℤ) + 1 - -(n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by omega
  simp only [vertexBox, Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, he,
    Int.toNat_natCast, pow_two]

theorem vertexBox_mono {n m : ℕ} (hnm : n ≤ m) : vertexBox n ⊆ vertexBox m := by
  intro z hz
  simp only [vertexBox, Finset.mem_Icc, Prod.le_def] at hz ⊢
  omega

/-- The `ℓ¹` length of an integer translation vector. -/
def translationRadius (u : ℤ × ℤ) : ℕ := u.1.natAbs + u.2.natAbs

theorem vertexBox_add_subset (n : ℕ) (u : ℤ × ℤ) :
    (vertexBox n).image (fun z => z + u) ⊆ vertexBox (n + translationRadius u) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have h1 : u.1 ≤ (u.1.natAbs : ℤ) := Int.le_natAbs
  have h2 : -u.1 ≤ (u.1.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (show -u.1 ≤ ((-u.1).natAbs : ℤ) from Int.le_natAbs)
  have h3 : u.2 ≤ (u.2.natAbs : ℤ) := Int.le_natAbs
  have h4 : -u.2 ≤ (u.2.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (show -u.2 ≤ ((-u.2).natAbs : ℤ) from Int.le_natAbs)
  simp only [vertexBox, Finset.mem_Icc, Prod.le_def, Prod.fst_add, Prod.snd_add,
    translationRadius, Nat.cast_add] at hx ⊢
  omega

theorem sum_translate_le (f : (ℤ × ℤ) → ℝ≥0∞) (hf : ∀ z, f z ≤ 1)
    (n : ℕ) (u : ℤ × ℤ) :
    ∑ z ∈ vertexBox n, f (z + u) ≤ ∑ z ∈ vertexBox n, f z +
      ((vertexBox (n + translationRadius u)).card - (vertexBox n).card : ℕ) := by
  have hsub := vertexBox_mono (Nat.le_add_right n (translationRadius u))
  calc
    _ = ∑ z ∈ (vertexBox n).image (fun z => z + u), f z := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact add_right_cancel hab
    _ ≤ ∑ z ∈ vertexBox (n + translationRadius u), f z :=
      Finset.sum_le_sum_of_subset (vertexBox_add_subset n u)
    _ = ∑ z ∈ vertexBox n, f z +
        ∑ z ∈ vertexBox (n + translationRadius u) \ vertexBox n, f z := by
      rw [← Finset.sum_sdiff hsub, add_comm]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _z ∈ vertexBox (n + translationRadius u) \ vertexBox n, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun z _ => hf z
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff_of_subset hsub]

/-- Relative number of extra vertices when the box radius grows by `K`. -/
def boxTranslationError (n K : ℕ) : ℝ≥0∞ :=
  ((vertexBox n).card : ℝ≥0∞)⁻¹ *
    ((vertexBox (n + K)).card - (vertexBox n).card : ℕ)

theorem boxTranslationError_eq (n K : ℕ) :
    boxTranslationError n K = ENNReal.ofReal
      (4 * K * (2 * (n : ℝ) + 1)⁻¹ + 4 * (K : ℝ) ^ 2 * ((2 * (n : ℝ) + 1)⁻¹) ^ 2) := by
  have he : (2 * (n + K) + 1) ^ 2 =
      (2 * n + 1) ^ 2 + (4 * K * (2 * n + 1) + 4 * K ^ 2) := by ring
  simp only [boxTranslationError, card_vertexBox, he, Nat.add_sub_cancel_left]
  rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  push_cast
  field_simp

theorem tendsto_boxTranslationError (K : ℕ) :
    Tendsto (fun n => boxTranslationError n K) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hi : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hh := ENNReal.tendsto_ofReal ((hi.const_mul (4 * (K : ℝ))).add
    ((hi.pow 2).const_mul (4 * (K : ℝ) ^ 2)))
  simpa only [mul_zero, zero_pow (by omega : 2 ≠ 0), add_zero, ENNReal.ofReal_zero,
    ← boxTranslationError_eq] using hh

theorem averagedLaw_shift_le (h : Plane →L[ℝ] ℝ) (P : Measure Config)
    [IsProbabilityMeasure P] (n : ℕ) (u : ℤ × ℤ) {A : Set State}
    (hA : MeasurableSet A) :
    averagedLaw h P n ((shiftState u) ⁻¹' A) ≤
      averagedLaw h P n A + boxTranslationError n (translationRadius u) := by
  rw [averagedLaw_apply h P n ((continuous_shiftState u).measurable hA),
    averagedLaw_apply h P n hA, boxTranslationError, ← mul_add]
  apply mul_le_mul' le_rfl
  have he z : (finiteState h n z) ⁻¹' ((shiftState u) ⁻¹' A) =
      (finiteState h n (z + u)) ⁻¹' A := by
    ext ω
    simp only [mem_preimage, shiftState_finiteState]
  simp_rw [he]
  exact sum_translate_le (fun z => P ((finiteState h n z) ⁻¹' A))
    (fun _ => prob_le_one) n u

end AhlbergHoffman.Strict.Calibration
