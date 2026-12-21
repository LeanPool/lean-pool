/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.PairMeasurable
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import LeanPool.KPZDirectedLandscape.FieldProbability.Chain.ClosePairs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring

/-! Dyadic distance shells and a summable bound uniform in every finite observation set. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem exists_fieldDyadicShell {Δ d : ℝ≥0} (hd : 0 < d) (hdΔ : d ≤ Δ) :
    ∃ j : ℕ, fieldDyadicRadius Δ (j + 1) < d ∧ d ≤ fieldDyadicRadius Δ j := by
  classical
  have ht : Tendsto (fieldDyadicRadius Δ) atTop (𝓝 0) := by
    change Tendsto (fun j => Δ * (1 / 2 : ℝ≥0) ^ j) atTop (𝓝 0)
    simpa only [mul_zero] using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0) < 1 by norm_num)).const_mul
        Δ
  have he : ∃ n : ℕ, fieldDyadicRadius Δ n < d := (ht.eventually (gt_mem_nhds hd)).exists
  have hn := Nat.find_spec he
  have hz : Nat.find he ≠ 0 := by
    intro hz
    rw [hz, fieldDyadicRadius, pow_zero, mul_one] at hn
    exact (not_lt_of_ge hdΔ) hn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hmin := Nat.find_min he (show j < Nat.find he by rw [hj]; exact Nat.lt_succ_self j)
  refine ⟨j, ?_, le_of_not_gt hmin⟩
  simpa only [hj] using hn

private theorem field_dyadic_weight_mul (Δ : ℝ≥0) (hΔ : 0 < Δ) (a b : ℝ) (j : ℕ) :
    fieldDyadicRadius Δ (j + 1) ^ (-b) * fieldDyadicRadius Δ j ^ a =
      ((1 / 2 : ℝ≥0) ^ (-b) * Δ ^ (a - b)) * ((1 / 2 : ℝ≥0) ^ (a - b)) ^ j := by
  have hh : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [fieldDyadicRadius, fieldDyadicRadius, pow_succ, NNReal.mul_rpow, NNReal.mul_rpow,
    NNReal.mul_rpow, ← NNReal.rpow_natCast_mul _ j, ← NNReal.rpow_natCast_mul _ j,
    ← NNReal.rpow_mul_natCast, show a - b = -b + a by ring, NNReal.rpow_add hΔ.ne',
    add_mul, NNReal.rpow_add hh, mul_comm (-b) (j : ℝ), mul_comm a (j : ℝ)]
  ring

private theorem field_budget_pow_le (K₀ K₁ m j : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqm : q ≤ m) :
    1 + ((K₀ + K₁ * j : ℕ) : ℝ≥0) ^ q ≤
      (1 + ((K₀ + K₁ : ℕ) : ℝ≥0) ^ q) * ((j + 1 : ℕ) : ℝ≥0) ^ m := by
  have hj : (1 : ℝ≥0) ≤ ((j + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_pos j
  have hk : K₀ + K₁ * j ≤ (K₀ + K₁) * (j + 1) := by
    calc
      _ ≤ (K₀ + K₁) + (K₀ + K₁) * j :=
        Nat.add_le_add (Nat.le_add_right _ _)
          (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      _ = _ := by ring
  have hqpow :
      ((K₀ + K₁ * j : ℕ) : ℝ≥0) ^ q ≤
        ((K₀ + K₁ : ℕ) : ℝ≥0) ^ q * ((j + 1 : ℕ) : ℝ≥0) ^ m := by
    have hc : ((K₀ + K₁ * j : ℕ) : ℝ≥0) ≤
        ((K₀ + K₁ : ℕ) : ℝ≥0) * ((j + 1 : ℕ) : ℝ≥0) := by exact_mod_cast hk
    refine (NNReal.rpow_le_rpow hc hq).trans ?_
    rw [NNReal.mul_rpow, ← NNReal.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow_of_exponent_le hj hqm) zero_le
  rw [add_mul, one_mul]
  exact add_le_add (one_le_pow₀ hj) hqpow

private theorem field_summable_shifted_poly_geometric (m : ℕ) {r : ℝ≥0} (hr : 0 < r)
    (hr₁ : r < 1) : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0) ^ m * r ^ j) := by
  apply NNReal.summable_coe.mp
  have hR : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg hR.le]; exact_mod_cast hr₁
  have h := summable_pow_mul_geometric_of_norm_lt_one m hnorm
  have hshift := ((summable_nat_add_iff 1).2 h).mul_right (r : ℝ)⁻¹
  convert hshift using 1
  funext j
  push_cast
  rw [pow_succ]
  field_simp [hR.ne']

private noncomputable def fieldShellMajorant (C Δ : ℝ≥0) (a b q : ℝ) (K₀ K₁ : ℕ)
    (j : ℕ) : ℝ≥0 :=
  (C * ((1 / 2 : ℝ≥0) ^ (-b) * Δ ^ (a - b)) * (1 + ((K₀ + K₁ : ℕ) : ℝ≥0) ^ q)) *
    (((j + 1 : ℕ) : ℝ≥0) ^ ⌈q⌉₊ * ((1 / 2 : ℝ≥0) ^ (a - b)) ^ j)

private theorem summable_fieldShellMajorant (C Δ : ℝ≥0) (a b q : ℝ) (hab : b < a)
    (K₀ K₁ : ℕ) : Summable (fieldShellMajorant C Δ a b q K₀ K₁) := by
  let r := (1 / 2 : ℝ≥0) ^ (a - b)
  have hr : 0 < r := NNReal.rpow_pos (by norm_num)
  have hr₁ : r < 1 := NNReal.rpow_lt_one (by norm_num) (sub_pos.mpr hab)
  exact (field_summable_shifted_poly_geometric ⌈q⌉₊ hr hr₁).mul_left _

private theorem fieldShellMajorant_ge (C Δ : ℝ≥0) (hΔ : 0 < Δ)
    (a b q : ℝ) (hq : 0 ≤ q) (K₀ K₁ : ℕ) (j : ℕ) :
    fieldDyadicRadius Δ (j + 1) ^ (-b) *
        ((C * fieldDyadicRadius Δ j ^ a) * (1 + ((K₀ + K₁ * j : ℕ) : ℝ≥0) ^ q)) ≤
      fieldShellMajorant C Δ a b q K₀ K₁ j := by
  let r := (1 / 2 : ℝ≥0) ^ (a - b)
  let L := C * ((1 / 2 : ℝ≥0) ^ (-b) * Δ ^ (a - b))
  let M := 1 + ((K₀ + K₁ : ℕ) : ℝ≥0) ^ q
  have heq : fieldDyadicRadius Δ (j + 1) ^ (-b) *
      (C * fieldDyadicRadius Δ j ^ a) = L * r ^ j := by
    rw [mul_left_comm, field_dyadic_weight_mul Δ hΔ]
    exact (mul_assoc _ _ _).symm
  rw [← mul_assoc, heq]
  calc
    _ ≤ (L * r ^ j) * (M * ((j + 1 : ℕ) : ℝ≥0) ^ ⌈q⌉₊) :=
      mul_le_mul_of_nonneg_left (field_budget_pow_le K₀ K₁ ⌈q⌉₊ j hq (Nat.le_ceil q)) zero_le
    _ = _ := by
      change _ = (L * M) * (((j + 1 : ℕ) : ℝ≥0) ^ ⌈q⌉₊ * r ^ j)
      ring

/-- A diameter-dependent constant obtained by summing the polynomial-geometric shell bound. -/
noncomputable def fieldFinitePairBound (C₀ Δ : ℝ≥0) (Q q b : ℝ) (p : ℝ≥0) : ℝ≥0 :=
  ∑' j, fieldShellMajorant (fieldClosePairFactor C₀ Q p q) Δ (q - Q) b q
    (⌈((C₀ * (Δ / 2) ^ (-Q) : ℝ≥0) : ℝ)⌉₊ + 1) ⌈Q⌉₊ j

private theorem fieldPairSup_le_shell_sum {S Ω : Type*} [MetricSpace S]
    (U : S → Ω → ℝ) (p b : ℝ) (hb : 0 ≤ b) (Δ : ℝ≥0) (hΔ : 0 < Δ)
    (hdiam : ∀ x y : S, nndist x y ≤ Δ) (F : ℕ → Ω → ℝ≥0∞)
    (hF : ∀ j x y, nndist x y ≤ fieldDyadicRadius Δ j → ∀ ω,
      (↑(nndist (U x ω) (U y ω) ^ p) : ℝ≥0∞) ≤ F j ω) (ω : Ω) :
    fieldPairSup U p b ω ≤
      ∑' j : ℕ, (↑(fieldDyadicRadius Δ (j + 1) ^ (-b)) : ℝ≥0∞) * F j ω := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ?_
  have hd : 0 < nndist x y := NNReal.coe_pos.mp (dist_pos.mpr hxy)
  obtain ⟨j, hj₁, hj₂⟩ := exists_fieldDyadicShell hd (hdiam x y)
  refine le_trans ?_ (ENNReal.le_tsum j)
  have hweight := NNReal.rpow_le_rpow_of_nonpos (fieldDyadicRadius_pos hΔ (j + 1))
    hj₁.le (neg_nonpos.mpr hb)
  rw [fieldPairMoment, div_eq_mul_inv, ← NNReal.rpow_neg, mul_comm, ENNReal.coe_mul]
  exact mul_le_mul' (ENNReal.coe_le_coe.mpr hweight) (hF j x y hj₂ ω)

private theorem lintegral_fieldPairSup_le_majorant {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace Ω] (μ : Measure Ω)
    (U : S → Ω → ℝ) (p b : ℝ) (hb : 0 ≤ b) (Δ : ℝ≥0) (hΔ : 0 < Δ)
    (hdiam : ∀ x y : S, nndist x y ≤ Δ) (F : ℕ → Ω → ℝ≥0∞) (hFm : ∀ j, Measurable (F j))
    (hF : ∀ j x y, nndist x y ≤ fieldDyadicRadius Δ j → ∀ ω,
      (↑(nndist (U x ω) (U y ω) ^ p) : ℝ≥0∞) ≤ F j ω)
    (A : ℝ≥0) (G : ℕ → ℝ≥0) (hG : Summable G)
    (hFI : ∀ j : ℕ, (↑(fieldDyadicRadius Δ (j + 1) ^ (-b)) : ℝ≥0∞) *
      (∫⁻ ω, F j ω ∂μ) ≤ (↑(A * G j) : ℝ≥0∞)) :
    ∫⁻ ω, fieldPairSup U p b ω ∂μ ≤ (↑(A * ∑' j, G j) : ℝ≥0∞) := by
  let w (j : ℕ) : ℝ≥0∞ := (↑(fieldDyadicRadius Δ (j + 1) ^ (-b)) : ℝ≥0∞)
  calc
    _ ≤ ∫⁻ ω, ∑' j, w j * F j ω ∂μ :=
      lintegral_mono (fieldPairSup_le_shell_sum U p b hb Δ hΔ hdiam F hF)
    _ = ∑' j, ∫⁻ ω, w j * F j ω ∂μ :=
      lintegral_tsum (fun j => ((hFm j).const_mul (w j)).aemeasurable)
    _ ≤ ∑' j, (↑(A * G j) : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum fun j => by
        rw [lintegral_const_mul _ (hFm j)]
        exact hFI j
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_tsum hG, ← ENNReal.tsum_mul_left];
      simp only [ENNReal.coe_mul]

/-- At each positive ambient diameter, one finite constant works for every finite subset and law. -/
theorem lintegral_fieldFinitePair_moment_le (C₀ Δ : ℝ≥0) (hΔ : 0 < Δ)
    (Q q b : ℝ) (p : ℝ≥0) (hq : Q < q) (hq₀ : 0 ≤ q) (hp : 0 < p)
    (hb : 0 ≤ b) (hba : b < q - Q)
    {K : Type*} [MetricSpace K] [BoundedSpace K]
    (hdiam : Metric.diam (univ : Set K) = (Δ : ℝ))
    (hcover : ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ Metric.diam (univ : Set K) →
      ∃ v : Finset K, (v.card : ℝ) ≤ (C₀ : ℝ) * (r : ℝ) ^ (-Q) ∧
        ∀ x : K, ∃ y ∈ v, dist x y ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset K) (U : s → Ω → ℝ)
    (A : ℝ≥0) (hU : ∀ x, Measurable (U x))
    (hA : ∀ x y, ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ (p : ℝ)) : ℝ≥0∞) ∂μ ≤
      (↑(A * nndist x y ^ q) : ℝ≥0∞)) :
    ∫⁻ ω, fieldPairSup U (p : ℝ) b ω ∂μ ≤ (↑(A * fieldFinitePairBound C₀ Δ Q q b p) : ℝ≥0∞) := by
  let K₀ := ⌈((C₀ * (Δ / 2) ^ (-Q) : ℝ≥0) : ℝ)⌉₊ + 1
  let K₁ := ⌈Q⌉₊
  let C := fieldClosePairFactor C₀ Q p q
  let G := fieldShellMajorant C Δ (q - Q) b q K₀ K₁
  have hG : Summable G := summable_fieldShellMajorant C Δ (q - Q) b q hba K₀ K₁
  have hdist (x y : s) : nndist x y ≤ Δ := NNReal.coe_le_coe.mp (by
    rw [← hdiam, ← dist_nndist]
    exact Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) (mem_univ (x : K))
      (mem_univ (y : K)))
  have hδle (j : ℕ) : (fieldDyadicRadius Δ j : ℝ) ≤ Metric.diam (univ : Set K) := by
    rw [hdiam]
    exact NNReal.coe_le_coe.mpr (fieldDyadicRadius_le Δ j)
  choose F hFm hF hFI using fun j : ℕ =>
    exists_fieldClosePair_moment_le s μ U hU C₀ (fieldDyadicRadius Δ j) Q q p A
      (fieldDyadicRadius_pos hΔ j) (hδle j) hq hq₀ hp hcover hA
      (fieldDyadicBudget C₀ Δ Q j) (fieldDyadicBudget_pos C₀ Δ Q j) (fieldDyadicBudget_le C₀ Δ Q j)
  refine lintegral_fieldPairSup_le_majorant μ U p b hb Δ hΔ hdist F hFm hF A G hG fun j => ?_
  refine (mul_le_mul_of_nonneg_left (hFI j) zero_le).trans ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fieldShellMajorant_ge C Δ hΔ (q - Q) b q hq₀ K₀ K₁ j) zero_le

end KPZDirectedLandscape.FieldProbability
