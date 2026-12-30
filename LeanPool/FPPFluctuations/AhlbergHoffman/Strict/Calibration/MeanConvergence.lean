/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.MeanError

/-! # Identification of the finite-law means

The sum of the potential errors cancels away from the boundary of the averaging box. The
boundary-mean estimate then gives convergence for each fixed lattice displacement.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem box_card_ratio_eq (n K : ℕ) :
    (((vertexBox (n + K)).card - (vertexBox n).card : ℕ) : ℝ) /
      ((vertexBox n).card : ℝ) =
        4 * K * (2 * (n : ℝ) + 1)⁻¹ +
          4 * (K : ℝ) ^ 2 * ((2 * (n : ℝ) + 1)⁻¹) ^ 2 := by
  have he : (2 * (n + K) + 1) ^ 2 =
      (2 * n + 1) ^ 2 + (4 * K * (2 * n + 1) + 4 * K ^ 2) := by ring
  simp only [card_vertexBox, he, Nat.add_sub_cancel_left]
  push_cast
  field_simp

theorem box_card_ratio_le (n K : ℕ) :
    (((vertexBox (n + K)).card - (vertexBox n).card : ℕ) : ℝ) /
      ((vertexBox n).card : ℝ) ≤ (4 * K + 4 * (K : ℝ) ^ 2) / (n + 1) := by
  rw [box_card_ratio_eq]
  have ha : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hi : 0 ≤ (2 * (n : ℝ) + 1)⁻¹ := inv_nonneg.mpr ha.le
  have hi1 : (2 * (n : ℝ) + 1)⁻¹ ≤ 1 :=
    (inv_le_one₀ ha).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hsq : ((2 * (n : ℝ) + 1)⁻¹) ^ 2 ≤ (2 * (n : ℝ) + 1)⁻¹ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hi1 hi
  have hrow : (n + 1) * (2 * (n : ℝ) + 1)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ ha).2 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hrow2 : (n + 1) * ((2 * (n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hrow
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
  have hb := add_le_add (mul_le_mul_of_nonneg_left hrow (by positivity : (0 : ℝ) ≤ 4 * K))
    (mul_le_mul_of_nonneg_left hrow2 (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ) ^ 2))
  convert hb using 1 <;> ring

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem abs_integral_averaged_increment_sub_le (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x)
    (n : ℕ) (u : ℤ × ℤ) (hn : translationRadius u ≤ n + 2) :
    |(∫ ξ, ξ (incrementIndex 0 u) ∂averagedLaw h P n) - h (toPlane u)| ≤
      ((∫ ω, boundaryDeviation μ ω (4 * (n + 1)) ∂P) / (n + 1)) *
        (4 * translationRadius u + 4 * (translationRadius u : ℝ) ^ 2) := by
  let q := meanError h P (2 * (n + 1))
  let δ := ∫ ω, boundaryDeviation μ ω (4 * (n + 1)) ∂P
  have hq : ∀ z ∈ vertexBox (n + translationRadius u), 0 ≤ q z ∧ q z ≤ δ := by
    intro z hz
    have hz' : z ∈ vertexBox (2 * (n + 1)) := vertexBox_mono (by omega) hz
    refine ⟨meanError_nonneg h _ hz', ?_⟩
    convert meanError_le hPF hmin h hdom _ hz' using 1
    dsimp only [δ]
    congr 1
    funext ω
    congr 1
    push_cast
    ring
  have he := abs_sum_sub_sum_le q (vertexBox_add_subset n u)
    (vertexBox_mono (Nat.le_add_right n (translationRadius u)))
    (Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab)) hq
  rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)] at he
  rw [Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab)] at he
  rw [integral_averaged_increment hPF hmin, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    _ ≤ ((vertexBox n).card : ℝ)⁻¹ *
        (δ * (((vertexBox (n + translationRadius u)).card - (vertexBox n).card : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = δ * ((((vertexBox (n + translationRadius u)).card - (vertexBox n).card : ℕ) : ℝ) /
        ((vertexBox n).card : ℝ)) := by ring
    _ ≤ δ * ((4 * translationRadius u + 4 * (translationRadius u : ℝ) ^ 2) / (n + 1)) :=
      mul_le_mul_of_nonneg_left (box_card_ratio_le n (translationRadius u))
        (integral_nonneg fun ω => BoundaryMean.boundaryDeviation_nonneg μ ω _)
    _ = _ := by ring

theorem tendsto_averaged_increment_mean (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    {μ : PlaneNorm} (h : Plane →L[ℝ] ℝ) (hdom : ∀ x, h x ≤ μ.val x)
    (hBM : MIBoundaryMean P μ) (u : ℤ × ℤ) :
    Tendsto (fun n => ∫ ξ, ξ (incrementIndex 0 u) ∂averagedLaw h P n) atTop
      (𝓝 (h (toPlane u))) := by
  have hscale : Tendsto (fun n : ℕ => (4 * (n + 1) : ℝ≥0)) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    obtain ⟨N, hN⟩ := exists_nat_ge (L : ℝ)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    change (L : ℝ) ≤ 4 * ((n : ℝ) + 1)
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    linarith only [hN, hnn, hn0]
  have hb : Tendsto (fun n : ℕ =>
      (∫ ω, boundaryDeviation μ ω (4 * (n + 1)) ∂P) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hh := ((hBM.2.comp hscale).const_mul 4)
    convert hh using 1
    · funext n
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, Function.comp_apply]
      field_simp
    · norm_num
  have hzero := hb.mul_const (4 * translationRadius u + 4 * (translationRadius u : ℝ) ^ 2)
  simp only [zero_mul] at hzero
  have hlo := hzero.neg.add_const (h (toPlane u))
  have hhi := hzero.add_const (h (toPlane u))
  simp only [neg_zero, zero_add] at hlo hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop (translationRadius u)] with n hn
    have hh := (abs_le.mp (abs_integral_averaged_increment_sub_le hPF hmin h hdom n u (by omega))).1
    linarith only [hh]
  · filter_upwards [eventually_ge_atTop (translationRadius u)] with n hn
    have hh := (abs_le.mp (abs_integral_averaged_increment_sub_le hPF hmin h hdom n u (by omega))).2
    linarith only [hh]

end AhlbergHoffman.Strict.Calibration
