/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ResamplingVarianceAuxBasic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Helpers for `resampling_variance_bound`: the centered weight and its variance

For a probability law `ν` on `ℝ≥0` and thresholds `ℓ < bHi` with `ν [0, ℓ] > 0`, the weight
`weight ν bHi ℓ u = (p_H / p_L) 1_{u ≤ ℓ} - 1_{u > bHi}` is centered with second moment `p_H + p_H²
/ p_L`; the sum of
its coordinates over an i.i.d. sample indexed by `ι` has second moment `|ι| (p_H + p_H² / p_L)`
(`integral_weight_sum_sq`). A bounded function and a bounded function of finite second moment
satisfy the
Cauchy--Schwarz bound `integral_mul_le_sqrt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux

/-! ### Bounded measurable functions -/

/-- A bounded measurable function is integrable for a probability measure. -/
theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure
  P]
    {F : Ω → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) : Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- Cauchy--Schwarz for a bounded function against a bounded function of second moment `∫ S²`. -/
theorem integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure
  P]
    {f S : Ω → ℝ} (hf : Measurable f) (hS : Measurable S) {B C : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ ω, |f ω| ≤ B) (hSC : ∀ ω, |S ω| ≤ C) :
    ∫ ω, f ω * S ω ∂P ≤ B * Real.sqrt (∫ ω, S ω ^ 2 ∂P) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hSC (Classical.choice (nonempty_of_isProbabilityMeasure
    P)))
  have hf2 : Integrable (fun ω => f ω ^ 2) P :=
    integrable_of_abs_le (C := B ^ 2) (hf.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfB ω) 2
  have hS2 : Integrable (fun ω => S ω ^ 2) P :=
    integrable_of_abs_le (C := C ^ 2) (hS.pow_const 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSC ω) 2
  have hfS : Integrable (fun ω => f ω * S ω) P :=
    integrable_of_abs_le (C := B * C) (hf.mul hS) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hfB ω) (hSC ω) (abs_nonneg _) hB
  set x := ∫ ω, f ω * S ω ∂P with hx
  set a := ∫ ω, f ω ^ 2 ∂P with ha
  set V := ∫ ω, S ω ^ 2 ∂P with hV
  have ha_le : a ≤ B ^ 2 := by
    have : ∫ ω, f ω ^ 2 ∂P ≤ ∫ _ω, B ^ 2 ∂P :=
      integral_mono hf2 (integrable_const _) fun ω => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfB ω) 2
    simpa using this
  have ha0 : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * x) * t + V := by
    intro t
    have h0 : 0 ≤ ∫ ω, (S ω - t * f ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have h1 : ∫ ω, (S ω - t * f ω) ^ 2 ∂P = V - 2 * t * x + t ^ 2 * a := by
      have : ∀ ω, (S ω - t * f ω) ^ 2 = S ω ^ 2 - (2 * t) * (f ω * S ω) + t ^ 2 * f ω ^ 2 :=
        fun ω => by ring
      have e1 : Integrable (fun ω => S ω ^ 2 - 2 * t * (f ω * S ω)) P := hS2.sub (hfS.const_mul _)
      have e2 : Integrable (fun ω => t ^ 2 * f ω ^ 2) P := hf2.const_mul _
      simp_rw [this]
      rw [integral_add e1 e2, integral_sub hS2 (hfS.const_mul _), integral_const_mul,
        integral_const_mul]
    nlinarith [h0, h1]
  have hdisc := discrim_le_zero hquad
  have hx2 : x ^ 2 ≤ B ^ 2 * V := by
    unfold discrim at hdisc
    nlinarith [hdisc, mul_le_mul_of_nonneg_right ha_le hV0]
  calc x ≤ |x| := le_abs_self x
    _ ≤ Real.sqrt (B ^ 2 * V) := Real.abs_le_sqrt hx2
    _ = B * Real.sqrt V := by
      rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

/-! ### The centered weight -/

/-- The centered weight `(p_H / p_L) 1_{u ≤ ℓ} - 1_{u > bHi}`. -/
noncomputable def weight (ν : Measure ℝ≥0) (bHi ℓ : ℝ≥0) (u : ℝ≥0) : ℝ :=
  (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal * (Set.Iic ℓ).indicator (fun _ => (1 : ℝ)) u -
    (Set.Ioi bHi).indicator (fun _ => (1 : ℝ)) u

variable (ν : Measure ℝ≥0) (bHi ℓ : ℝ≥0)

theorem measurable_weight : Measurable (weight ν bHi ℓ) := by
  unfold weight
  exact ((measurable_const.indicator measurableSet_Iic).const_mul _).sub
    (measurable_const.indicator measurableSet_Ioi)

theorem abs_weight_le (u : ℝ≥0) :
    |weight ν bHi ℓ u| ≤ (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal + 1 := by
  have h0 : 0 ≤ (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal := by positivity
  unfold weight
  by_cases h1 : u ∈ Set.Iic ℓ <;> by_cases h2 : u ∈ Set.Ioi bHi <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true] <;>
    rw [abs_le] <;> constructor <;> linarith

variable [IsProbabilityMeasure ν]

theorem integral_weight (hL : 0 < ν (Set.Iic ℓ)) : ∫ u, weight ν bHi ℓ u ∂ν = 0 := by
  have hL' : (ν (Set.Iic ℓ)).toReal ≠ 0 := (ENNReal.toReal_pos hL.ne' (measure_ne_top _ _)).ne'
  have i1 : Integrable ((Set.Iic ℓ).indicator (fun _ : ℝ≥0 => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have i2 : Integrable ((Set.Ioi bHi).indicator (fun _ : ℝ≥0 => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  unfold weight
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul, integral_indicator_const _
    measurableSet_Iic,
    integral_indicator_const _ measurableSet_Ioi]
  simp only [Measure.real, smul_eq_mul, mul_one]
  field_simp
  simp

theorem integral_weight_sq (hℓ : ℓ < bHi) (hL : 0 < ν (Set.Iic ℓ)) :
    ∫ u, weight ν bHi ℓ u ^ 2 ∂ν =
      (ν (Set.Ioi bHi)).toReal + (ν (Set.Ioi bHi)).toReal ^ 2 / (ν (Set.Iic ℓ)).toReal := by
  have hL' : (ν (Set.Iic ℓ)).toReal ≠ 0 := (ENNReal.toReal_pos hL.ne' (measure_ne_top _ _)).ne'
  have i1 : Integrable ((Set.Iic ℓ).indicator (fun _ : ℝ≥0 => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have i2 : Integrable ((Set.Ioi bHi).indicator (fun _ : ℝ≥0 => (1 : ℝ))) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hpt : ∀ u : ℝ≥0, weight ν bHi ℓ u ^ 2 =
      ((ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal) ^ 2 * (Set.Iic ℓ).indicator (fun _ =>
        (1 : ℝ)) u +
        (Set.Ioi bHi).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    unfold weight
    by_cases h1 : u ≤ ℓ
    · have h2 : ¬ bHi < u := not_lt.2 (h1.trans hℓ.le)
      simp [Set.indicator_of_mem, h1, h2]
    · by_cases h2 : bHi < u
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hpt]
  rw [integral_add (i1.const_mul _) i2, integral_const_mul, integral_indicator_const _
    measurableSet_Iic,
    integral_indicator_const _ measurableSet_Ioi]
  simp only [Measure.real, smul_eq_mul, mul_one]
  field_simp
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The integral of a function of one coordinate of an i.i.d. sample. -/
theorem integral_comp_eval {g : ℝ≥0 → ℝ} (hg : Measurable g) (i : ι) :
    ∫ τ, g (τ i) ∂(Measure.pi fun _ : ι => ν) = ∫ u, g u ∂ν := by
  have h := measurePreserving_eval (fun _ : ι => ν) i
  calc ∫ τ, g (τ i) ∂(Measure.pi fun _ : ι => ν)
      = ∫ u, g u ∂(Measure.map (Function.eval i) (Measure.pi fun _ : ι => ν)) :=
        (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ u, g u ∂ν := by rw [h.map_eq]

omit [DecidableEq ι] in
theorem integral_weight_sum_sq (hℓ : ℓ < bHi) (hL : 0 < ν (Set.Iic ℓ)) :
    ∫ τ, (∑ i : ι, weight ν bHi ℓ (τ i)) ^ 2 ∂(Measure.pi fun _ : ι => ν) =
      (Fintype.card ι : ℝ) *
        ((ν (Set.Ioi bHi)).toReal + (ν (Set.Ioi bHi)).toReal ^ 2 / (ν (Set.Iic ℓ)).toReal) := by
  classical
  set M := (ν (Set.Ioi bHi)).toReal / (ν (Set.Iic ℓ)).toReal + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hwm : ∀ i : ι, Measurable fun τ : ι → ℝ≥0 => weight ν bHi ℓ (τ i) := fun i =>
    (measurable_weight ν bHi ℓ).comp (measurable_pi_apply i)
  have hint : ∀ i j : ι, Integrable (fun τ : ι → ℝ≥0 => weight ν bHi ℓ (τ i) * weight ν bHi ℓ (τ j))
      (Measure.pi fun _ : ι => ν) := fun i j =>
    integrable_of_abs_le (C := M * M) ((hwm i).mul (hwm j)) fun τ => by
      rw [abs_mul]
      exact mul_le_mul (abs_weight_le ν bHi ℓ _) (abs_weight_le ν bHi ℓ _) (abs_nonneg _) hM0
  have hsq : ∀ τ : ι → ℝ≥0, (∑ i : ι, weight ν bHi ℓ (τ i)) ^ 2 =
      ∑ i : ι, ∑ j : ι, weight ν bHi ℓ (τ i) * weight ν bHi ℓ (τ j) := fun τ => by
    rw [sq, Finset.sum_mul_sum]
  have hij : ∀ i j : ι, ∫ τ, weight ν bHi ℓ (τ i) * weight ν bHi ℓ (τ j) ∂(Measure.pi fun _ : ι =>
    ν) =
      if i = j then (ν (Set.Ioi bHi)).toReal + (ν (Set.Ioi bHi)).toReal ^ 2 / (ν (Set.Iic ℓ)).toReal
      else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, ← integral_weight_sq ν bHi ℓ hℓ hL]
      have := integral_comp_eval ν (g := fun u => weight ν bHi ℓ u * weight ν bHi ℓ u)
        ((measurable_weight ν bHi ℓ).mul (measurable_weight ν bHi ℓ)) i
      simp only [sq]
      exact this
    · rw [ite_eq_right h]
      have hind := iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ => weight ν bHi ℓ)
        (fun _ => (measurable_weight ν bHi ℓ).aemeasurable)
      have := (hind.indepFun h).integral_mul_eq_mul_integral (hwm i).aestronglyMeasurable
        (hwm j).aestronglyMeasurable
      have e1 := integral_comp_eval ν (measurable_weight ν bHi ℓ) i
      have e2 := integral_comp_eval ν (measurable_weight ν bHi ℓ) j
      rw [integral_weight ν bHi ℓ hL] at e1 e2
      simpa [Pi.mul_def, e1, e2] using this
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hij]
  simp [Finset.sum_ite_eq]
  ring

end AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux
