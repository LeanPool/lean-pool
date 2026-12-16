/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Fields
import LeanPool.FPPFluctuations.Lattice.RegPredictable.FiniteSums
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Data.Int.ModEq

/-! Conditional centering and the variance bound for the sum over columns. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.EfronStein CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

section Column

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
variable (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
variable (μ : PtNorm 1) (η t : ℝ) (v : ℝ≥0) (n b : ℕ)
variable (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
variable (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) (i : ℤ)

local notation "V" => regVarianceTest F P μ η t v n b γ i
local notation "Y" => regHeights μ η n t i

include hγ in
theorem reg_integrable_varianceTest : Integrable V P :=
  (integrable_const (∑ y ∈ Y, ((regVarianceFinset i y b).card : ℝ))).mono'
    ((reg_stronglyMeasurable_varianceTest F P μ η t v n b γ i).mono
      (regPast_le (i + b))).aestronglyMeasurable (reg_ae_norm_varianceTest_le F P μ η t v n b γ hγ
        i)

include hγ in
theorem reg_integrable_varianceTest_sq : Integrable (fun ω => V ω ^ 2) P := by
  simpa only [pow_two] using reg_integrable_mul_of_norm_le
    (reg_integrable_varianceTest F P μ η t v n b γ hγ i)
    (reg_integrable_varianceTest F P μ η t v n b γ hγ i).aestronglyMeasurable
    (reg_ae_norm_varianceTest_le F P μ η t v n b γ hγ i)

omit [IsProbabilityMeasure F] [IsProbabilityMeasure P] in
private theorem reg_varianceTest_resample (ω ξ : Config 1) :
    V (resample (regPastEdges i) ω ξ) =
      ∑ e ∈ regFreshUnion Y i b,
        regFreshCoeff Y i b (fun y => regPosterior P γ i y ω) e * regCenteredWeight F v e ξ := by
  rw [← reg_sum_boxes_eq_sum_freshUnion, reg_varianceTest_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp : regPosterior P γ i y (resample (regPastEdges i) ω ξ) = regPosterior P γ i y ω :=
    reg_past_measurable_congr stronglyMeasurable_condExp.measurable
      (fun e he => resample_apply_of_mem he)
  rw [hp]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hf : e ∉ regPastEdges i := fun hpast =>
    Set.disjoint_left.mp (regVarianceEdges_disjoint_past i y b) (reg_mem_varianceFinset.mp he) hpast
  simp only [regCenteredWeight, resample_apply_of_notMem hf]

include hP in
omit [IsProbabilityMeasure P] in
private theorem reg_condExp_past {f : Config 1 → ℝ}
    (hm : Measurable f) (hf : Integrable f P) :
    P[f | regPast i] =ᵐ[P] fun ω => ∫ ξ, f (resample (regPastEdges i) ω ξ) ∂P := by
  rw [regPast_eq_coordinateSigma, IsIIDWeights.eq_infinitePi hP]
  exact condExp_coordinateSigma_ae_eq (fun _ : Edge 1 => F) (regPastEdges i) hm
    (IsIIDWeights.eq_infinitePi hP ▸ hf)

include hγ hP in
theorem reg_condExp_varianceTest :
    P[V | regPast i] =ᵐ[P] (fun _ => 0) := by
  have hm := ((reg_stronglyMeasurable_varianceTest F P μ η t v n b γ i).mono
    (regPast_le (i + b))).measurable
  refine (reg_condExp_past F P hP i hm
    (reg_integrable_varianceTest F P μ η t v n b γ hγ i)).trans (ae_of_all _ fun ω => ?_)
  simp only [reg_varianceTest_resample]
  rw [integral_finsetSum _ (fun e _ => (reg_integrable_centeredWeight F P v e).const_mul _)]
  simp only [integral_const_mul, reg_integral_centeredWeight F P hP, mul_zero,
    Finset.sum_const_zero]

include hγ hP in
theorem reg_integral_varianceTest_sq_le (hb : 1 ≤ b) :
    (∫ ω, V ω ^ 2 ∂P) ≤ (1764 : ℝ) * (b : ℝ) ^ 3 *
      ∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P := by
  classical
  have hm := ((reg_stronglyMeasurable_varianceTest F P μ η t v n b γ i).mono
    (regPast_le (i + b))).measurable
  have hi := reg_integrable_varianceTest_sq F P μ η t v n b γ hγ i
  have hcond := reg_condExp_past F P hP i (hm.pow_const 2) hi
  rw [← integral_condExp (regPast_le i) (f := fun ω => V ω ^ 2), integral_congr_ae hcond]
  let G (ω : Config 1) := ∑ y ∈ Y, regPosterior P γ i y ω ^ 2
  have hp₂ (y : ℤ) : Integrable (fun ω => regPosterior P γ i y ω ^ 2) P := by
    have hp : Integrable (regPosterior P γ i y) P := integrable_condExp
    simpa only [pow_two] using reg_integrable_mul_of_norm_le hp hp.aestronglyMeasurable
      (reg_ae_norm_posterior_le P γ hγ i y)
  have hG : Integrable G P := integrable_finsetSum _ fun y _ => hp₂ y
  rw [← integral_finsetSum _ (fun y _ => hp₂ y), ← integral_const_mul]
  refine integral_mono (integrable_condExp.congr hcond) (hG.const_mul _) fun ω => ?_
  let c := regFreshCoeff Y i b (fun y => regPosterior P γ i y ω)
  let X (e : Edge 1) : Config 1 → ℝ := fun ξ => c e * regCenteredWeight F v e ξ
  have hi₂ (e f : Edge 1) : Integrable (fun ξ => X e ξ * X f ξ) P := by
    have hg := reg_integrable_mul_of_norm_le (reg_integrable_centeredWeight F P v e)
      (reg_measurable_centeredWeight F v f).aestronglyMeasurable
      (ae_of_all _ (reg_norm_centeredWeight_le F v f))
    convert hg.const_mul (c e * c f) using 1
    funext ξ
    dsimp [X]
    ring
  have hz (e f : Edge 1) (hef : e ≠ f) : (∫ ξ, X e ξ * X f ξ ∂P) = 0 := by
    calc
      (∫ ξ, X e ξ * X f ξ ∂P) =
          ∫ ξ, (c e * c f) * (regCenteredWeight F v e ξ * regCenteredWeight F v f ξ) ∂P :=
        integral_congr_ae (ae_of_all _ fun ξ => mul_mul_mul_comm _ _ _ _)
      _ = 0 := by
        rw [integral_const_mul, reg_integral_centeredWeight_mul_eq_zero F P hP v hef, mul_zero]
  simp only [reg_varianceTest_resample]
  change (∫ ξ, (∑ e ∈ regFreshUnion Y i b, X e ξ) ^ 2 ∂P) ≤ _
  rw [reg_integral_sq_sum_of_orthogonal _ X (fun e _ f _ => hi₂ e f) (fun e _ f _ => hz e f)]
  refine (Finset.sum_le_sum (fun e _ => ?_)).trans
    (reg_sum_freshCoeff_sq_le Y i b hb fun y => regPosterior P γ i y ω)
  calc
    (∫ ξ, X e ξ ^ 2 ∂P) ≤ ∫ _ : Config 1, c e ^ 2 ∂P := by
      refine integral_mono (by simpa only [pow_two] using hi₂ e e) (integrable_const _) fun ξ => ?_
      dsimp [X]
      rw [mul_pow]
      have hB := reg_norm_centeredWeight_le F v e ξ
      rw [Real.norm_eq_abs] at hB
      have hs := pow_le_pow_left₀ (abs_nonneg _) hB 2
      exact mul_le_of_le_one_right (sq_nonneg _) (by simpa only [sq_abs, one_pow] using hs)
    _ = _ := by simp [c]

end Column

private theorem reg_col_gap_of_emod_eq (b : ℕ) (hb : 1 ≤ b) {i j : ℤ} (hij : i < j)
    (h : i % (b : ℤ) = j % (b : ℤ)) : i + b ≤ j := by
  have hdiv : (b : ℤ) ∣ j - i := Int.modEq_iff_dvd.mp h
  obtain ⟨k, hk⟩ := hdiv
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hk' : (0 : ℤ) < k := by
    by_contra! hkn
    have := mul_nonpos_of_nonneg_of_nonpos hb'.le hkn
    omega
  have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hb'.le
  omega

theorem reg_integral_variance_test_sq_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (v : ℝ≥0) (η t : ℝ) (n b : ℕ) (hb : 1 ≤ b)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) :
    let V := fun ω => ∑ i ∈ regMiddle n, regVarianceTest F P μ η t v n b γ i ω
    let S := ∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P
    Integrable V P ∧ Integrable (fun ω => V ω ^ 2) P ∧ (∫ ω, V ω ∂P) = 0 ∧
      (∫ ω, V ω ^ 2 ∂P) ≤ (20000 : ℝ) * (b : ℝ) ^ 4 * S := by
  classical
  let X := regVarianceTest F P μ η t v n b γ
  let I := regMiddle n
  let V := fun ω => ∑ i ∈ I, X i ω
  let B := fun i => ∑ y ∈ regHeights μ η n t i, ((regVarianceFinset i y b).card : ℝ)
  let W := fun i => ∑ y ∈ regHeights μ η n t i, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P
  have hX := reg_integrable_varianceTest F P μ η t v n b γ hγ
  have hB := reg_ae_norm_varianceTest_le F P μ η t v n b γ hγ
  have hV : Integrable V P := integrable_finsetSum I fun i _ => hX i
  have hVb : ∀ᵐ ω ∂P, ‖V ω‖ ≤ ∑ i ∈ I, B i := by
    filter_upwards [(ae_all_iff (μ := P)).2 hB] with ω hw
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hw i)
  have hV₂ : Integrable (fun ω => V ω ^ 2) P := by
    simpa only [pow_two] using reg_integrable_mul_of_norm_le hV hV.aestronglyMeasurable hVb
  have hX0 (i : ℤ) : (∫ ω, X i ω ∂P) = 0 := by
    rw [← integral_condExp (regPast_le i) (f := X i),
      integral_congr_ae (reg_condExp_varianceTest F P hP μ η t v n b γ hγ i), integral_zero]
  refine ⟨hV, hV₂, ?_, ?_⟩
  · rw [integral_finsetSum I (fun i _ => hX i)]
    exact Finset.sum_eq_zero fun i _ => hX0 i
  let R : Finset ℤ := Finset.Ico 0 (b : ℤ)
  let r := fun j : ℤ => j % (b : ℤ)
  let J := fun k => I.filter (fun j => r j = k)
  let Z := fun k ω => ∑ j ∈ J k, X j ω
  have hr (j : ℤ) : r j ∈ R := by
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩
  have hR : R.card = b := by simp [R, Int.card_Ico]
  have hdecomp (ω : Config 1) : V ω = ∑ k ∈ R, Z k ω :=
    (Finset.sum_fiberwise_of_maps_to (fun j _ => hr j) (fun j => X j ω)).symm
  have hi₂ (i j : ℤ) : Integrable (fun ω => X i ω * X j ω) P :=
    reg_integrable_mul_of_norm_le (hX i) (hX j).aestronglyMeasurable (hB j)
  have horth (i j : ℤ) (hij : i < j) (hrij : r i = r j) :
      (∫ ω, X i ω * X j ω ∂P) = 0 := by
    have hm := (reg_stronglyMeasurable_varianceTest F P μ η t v n b γ i).mono
      (regPast_mono (reg_col_gap_of_emod_eq b hb hij hrij))
    have hpull := condExp_mul_of_stronglyMeasurable_left hm (hi₂ i j) (hX j)
    change (∫ ω, (X i * X j) ω ∂P) = 0
    rw [← integral_condExp (regPast_le j), integral_congr_ae hpull]
    have hz : X i * P[X j | regPast j] =ᵐ[P] fun _ => 0 := by
      filter_upwards [reg_condExp_varianceTest F P hP μ η t v n b γ hγ j] with ω hw
      change X i ω * P[X j | regPast j] ω = 0
      rw [hw, mul_zero]
    rw [integral_congr_ae hz, integral_zero]
  have hZ₂ (k : ℤ) : Integrable (fun ω => Z k ω ^ 2) P := by
    simp only [Z, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi₂ j i
  have hZ (k : ℤ) : (∫ ω, Z k ω ^ 2 ∂P) = ∑ j ∈ J k, ∫ ω, X j ω ^ 2 ∂P := by
    refine reg_integral_sq_sum_of_orthogonal _ X (fun i _ j _ => hi₂ i j) ?_
    intro i hi j hj hij
    have heq : r i = r j := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2.symm)
    rcases lt_or_gt_of_ne hij with h | h
    · exact horth i j h heq
    · simpa only [mul_comm] using horth j i h heq.symm
  change (∫ ω, V ω ^ 2 ∂P) ≤ (20000 : ℝ) * (b : ℝ) ^ 4 * ∑ i ∈ I, W i
  calc
    (∫ ω, V ω ^ 2 ∂P) ≤ ∫ ω, (b : ℝ) * ∑ k ∈ R, Z k ω ^ 2 ∂P := by
      refine integral_mono hV₂ ((integrable_finsetSum R fun k _ => hZ₂ k).const_mul _) fun ω => ?_
      rw [hdecomp, ← hR]
      exact sq_sum_le_card_mul_sum_sq
    _ = (b : ℝ) * ∑ j ∈ I, ∫ ω, X j ω ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ (fun k _ => hZ₂ k)]
      simp only [hZ]
      rw [Finset.sum_fiberwise_of_maps_to (fun j _ => hr j)]
    _ ≤ (b : ℝ) * ∑ j ∈ I, (1764 : ℝ) * (b : ℝ) ^ 3 * W j := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        reg_integral_varianceTest_sq_le F P hP μ η t v n b γ hγ j hb) (by positivity)
    _ = (1764 : ℝ) * (b : ℝ) ^ 4 * ∑ i ∈ I, W i := by rw [← Finset.mul_sum]; ring
    _ ≤ (20000 : ℝ) * (b : ℝ) ^ 4 * ∑ i ∈ I, W i := by
      have hW : 0 ≤ ∑ i ∈ I, W i := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      gcongr
      norm_num

end FPPLattice
