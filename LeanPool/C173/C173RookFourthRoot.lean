/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthDensity
public import LeanPool.C173.C173RootContrastTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Fixed-window fourth root coefficient using the exact RN expansion -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace C173.RookPath

variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- Dividing a quantitative order-five density residual by u⁴ is legitimate
on the positive chart, with a genuinely first-order L² residual. -/
theorem scaled_fourth_remainder {r s q : Y → ℝ} {u C : ℝ} (hu : 0 < u) (_hC : 0 ≤ C)
    (h : MemLp (fun y ↦ r y - s y - u ^ 4 * q y) 2 Q)
    (hE : lpNorm (fun y ↦ r y - s y - u ^ 4 * q y) 2 Q ≤ C * u ^ 5) :
    let E := fun y ↦ (u ^ 4)⁻¹ * (r y-s y)-q y
    MemLp E 2 Q ∧ eLpNorm E 2 Q ≤ ENNReal.ofReal (C * u) := by
  let A (y : Y) := r y-s y-u ^ 4 * q y
  let B (y : Y) := (u ^ 4)⁻¹ * (r y-s y)-q y
  have hAB : B = (u ^ 4)⁻¹ • A := by
    funext y
    change (u ^ 4)⁻¹ * (r y-s y)-q y = (u ^ 4)⁻¹ * (r y-s y-u ^ 4 * q y)
    field_simp [hu.ne']
  change MemLp B 2 Q ∧ eLpNorm B 2 Q ≤ _
  rw [hAB]
  refine ⟨h.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hu 4)), ← ofReal_lpNorm h]
  calc
    _ ≤ ENNReal.ofReal (u ^ 4)⁻¹ * ENNReal.ofReal (C * u ^ 5) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hE)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hu.le 4))]
      congr 1
      field_simp [hu.ne']

omit [IsProbabilityMeasure Q] in
private theorem L2_sq_linear_to_zero' {f : ℝ → Y → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ u, 0 < u → u ≤ δ → MemLp (f u) 2 Q ∧ eLpNorm (f u) 2 Q ≤ ENNReal.ofReal (C * u)) :
    Tendsto (fun u ↦ ∫ y, (f u y) ^ 2 ∂Q) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hId : Tendsto (fun u : ℝ ↦ u) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (fun u ↦ (C * u) ^ 2) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul hId).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hsmall
  have hu' : 0 < u := hu
  obtain ⟨hf, hb⟩ := h u hu' hsmall
  have hI : 0 ≤ ∫ y, (f u y) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
  rw [C173.eLpNorm_two_eq_sqrt_integral_sq hf] at hb
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (mul_nonneg hC
    hu'.le)] at he
  calc
    _ = (Real.sqrt (∫ y, (f u y) ^ 2 ∂Q)) ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2

omit [IsProbabilityMeasure Q] in
private theorem first_order_in_measure {r : ℝ → Y → ℝ}
    {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ u, 0 < u → u ≤ δ → eLpNorm (fun y ↦ r u y - 1) 10 Q ≤ ENNReal.ofReal (C * u)) :
    TendstoInMeasure Q r (𝓝[Set.Ioi (0 : ℝ)] 0) (fun _ ↦ 1) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 10) (by norm_num)
  have hId : Tendsto (fun u : ℝ ↦ u) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hU : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (C * u)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun u : ℝ ↦ C * u) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (C * 0)).comp ((tendsto_const_nhds (x := C)).mul hId)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hsmall
  exact h u hu hsmall

/-- Quantitative physical density jets on a one-sided chart are sufficient
for the exact half-coefficient strong-root limit. Values outside the chart
carry no differentiability assumption. -/
theorem fourth_root_from_actual_error {r s : ℝ → Y → ℝ} {q : Y → ℝ}
    (hr : ∀ u, Measurable (r u)) (hs : ∀ u, Measurable (s u))
    (hn : ∀ u y, 0 ≤ r u y ∧ 0 ≤ s u y) (hq : MemLp q 2 Q)
    {δ C A B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (h : ∀ u, 0 < u → u ≤ δ →
      let E := fun y ↦ r u y - s u y - u ^ 4 * q y
      MemLp E 2 Q ∧ lpNorm E 2 Q ≤ C * u ^ 5)
    (hR : ∀ u, 0 < u → u ≤ δ → eLpNorm (fun y ↦ r u y - 1) 10 Q ≤ ENNReal.ofReal (A * u))
    (hS : ∀ u, 0 < u → u ≤ δ → eLpNorm (fun y ↦ s u y - 1) 10 Q ≤ ENNReal.ofReal (B * u)) :
    (∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0,
      MemLp (fun y ↦ (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2) 2 Q) ∧
    Tendsto (fun u ↦ ∫ y, ((u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))-q y/2) ^ 2 ∂Q)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  let t (u : ℝ) : ℝ := if 0 < u ∧ u ≤ δ then (u ^ 4)⁻¹ else 0
  have hchart : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < u ∧ u ≤ δ := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hU
    exact ⟨hu, hU⟩
  have ht : t =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] fun u ↦ (u ^ 4)⁻¹ := by
    filter_upwards [hchart] with u hu
    exact ite_eq_left hu
  have hp (u : ℝ) (hu : 0 < u) (hU : u ≤ δ) :=
    scaled_fourth_remainder hu hC (h u hu hU).1 (h u hu hU).2
  have hD (u : ℝ) : MemLp (fun y ↦ t u * (r u y-s u y)-q y) 2 Q := by
    by_cases hu : 0 < u ∧ u ≤ δ
    · rw [show t u = (u ^ 4)⁻¹ from ite_eq_left hu]
      exact (hp u hu.1 hu.2).1
    · rw [show t u = 0 from ite_eq_right hu]
      simp only [zero_mul, zero_sub]
      exact hq.neg
  have hE := L2_sq_linear_to_zero' hδ hC hp
  have heq : (fun u ↦ ∫ y, ((u ^ 4)⁻¹ * (r u y-s u y)-q y) ^ 2 ∂Q) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun u ↦ ∫ y, (t u * (r u y-s u y)-q y) ^ 2 ∂Q) := by
    filter_upwards [ht] with u hu
    rw [hu]
  have hR10 : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      eLpNorm (fun y ↦ r u y-1) 10 Q ≤ ENNReal.ofReal (A * u) := by
    filter_upwards [hchart] with u hu using hR u hu.1 hu.2
  have hTail := C173.root_contrast_tail_tendsto (f := r) (g := s) 4 10 (by decide) hA hR10
  have hTE : (fun u ↦ ((u ^ 4)⁻¹) ^ 2 * (Q {y | r u y < 1/2 ∧ s u y < 1/2}).toReal)
    =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun u ↦ (t u) ^ 2 * (Q {y | r u y < 1/2 ∧ s u y < 1/2}).toReal) := by
    filter_upwards [ht] with u hu
    rw [hu]
  obtain ⟨hM, hResult⟩ := C173.root_contrast_sq_integral_tendsto hr hs
    (fun u ↦ Eventually.of_forall (hn u)) hq (first_order_in_measure hδ hR)
    (first_order_in_measure hδ hS) hD (hE.congr' heq) (hTail.congr' hTE)
  constructor
  · filter_upwards [ht] with u hu
    rw [← hu]
    exact hM u
  · apply hResult.congr'
    filter_upwards [ht] with u hu
    rw [hu]

end C173.RookPath
