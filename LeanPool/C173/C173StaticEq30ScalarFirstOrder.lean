/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30ScalarQuotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First-order integer Lp bounds and one-sided convergence in measure
for the exact normalized static Gibbs quotient. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Topology

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open RootDensity (initialBright)

private theorem actual_stiffness_posDef (G : PairGraph) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) : (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

/-- The literal normalized shifted-kernel static Gibbs quotient is measurable
in the scalar observation, including under its total real definition. -/
theorem normalized_scalar_quotient_measurable (G : PairGraph) (α κ T u : ℝ) :
    Measurable (fun y ↦ (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
      gibbsDenominator G α κ T u) := by
  have hm : Measurable (fun x : Site → ℝ ↦ Real.exp (-u * Call36.staticQuartic T x)) := by
    unfold Call36.staticQuartic
    fun_prop
  exact hm.stronglyMeasurable.integral_kernel.measurable.div measurable_const

/-- The total real quotient of the two nonnegative physical exponential
integrals is nonnegative. Positivity of the denominator on the chart is a
separate, already proven fact. -/
theorem normalized_scalar_quotient_nonneg (G : PairGraph) (α κ T u y : ℝ) :
    0 ≤ (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
      gibbsDenominator G α κ T u := by
  unfold gibbsDenominator
  exact div_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- The actual normalized scalar Gibbs tilt differs from 1 in positive
integer Lp by at most a physical finite constant times right coupling.
In particular it supplies the p=10 tail input for fourth-order root transfer. -/
theorem normalized_scalar_quotient_first_order (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (p : ℕ) (hp : p ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → u ≤ δ →
      let r := fun y ↦ (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
        gibbsDenominator G α κ T u
      MemLp (fun y ↦ r y-1) p (observedReference G α κ T) ∧
      eLpNorm (fun y ↦ r y-1) p (observedReference G α κ T) ≤ ENNReal.ofReal (C * u) := by
  let Q := initialReference G α κ T
  let B : (Site → ℝ) → ℝ := initialBright
  let O := Q.map B
  let β := Call36.staticQuartic (ι := Site) T
  let M := initialActionMean G α κ T
  let E := eLpNorm β p Q
  let _ : IsProbabilityMeasure Q := initial_reference_isProbability G hα hκ hT
  let _ : IsProbabilityMeasure (gibbsMeasure 0 0 (pairStiffness G α κ) T) :=
    initial_reference_isProbability G hα hκ hT
  have hB : Measurable B := by unfold B initialBright; fun_prop
  let _ : IsProbabilityMeasure O :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hO : O ≠ 0 := by
    intro h
    have he : O Set.univ = 1 := measure_univ
    rw [h] at he
    simp at he
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hβ := Call36.staticQuartic_memLp (pairStiffness G α κ)
    (actual_stiffness_posDef G hα hκ) hT p hp
  have hE : E < ∞ := hβ.eLpNorm_lt_top
  have hβn (x : Site → ℝ) : 0 ≤ β x := by
    unfold β Call36.staticQuartic
    positivity
  have hM : 0 ≤ M := integral_nonneg hβn
  obtain ⟨δ, hδ, hchart⟩ := static_gibbs_donor_chart G hα hκ hT
  let C := 2 * (E.toReal + M)
  refine ⟨δ, C, hδ, by positivity, ?_⟩
  intro u hu huδ
  let D := gibbsDenominator G α κ T u
  let F (x : Site → ℝ) := Real.exp (-u * β x)
  let U (y : ℝ) := ∫ x, F x ∂scalarKernel G α κ T y
  let W := fun y ↦ U y-1
  have hD : 1/2 ≤ D := (hchart u hu huδ).1
  have hd : 0 < D := (by norm_num : (0 : ℝ) < 1/2).trans_le hD
  have hdInv : D⁻¹ ≤ 2 := by
    simpa using (inv_le_inv₀ hd (by norm_num : (0 : ℝ) < 1/2)).2 hD
  have hDb := actual_gibbs_denominator_bounds G hα hκ hT hu
  have hDeviation : 0 ≤ 1-D ∧ 1-D ≤ u * M := by
    change 1-u * M ≤ D ∧ D ≤ 1 at hDb
    constructor <;> linarith only [hDb.1, hDb.2]
  have hFm : Measurable F := by unfold F β Call36.staticQuartic; fun_prop
  have hFe (x : Site → ℝ) : F x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hu) (hβn x))
  have hFi : Integrable F Q := by
    apply (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hFe x
  have hFerror : eLpNorm (fun x ↦ F x-1) p Q ≤ ENNReal.ofReal u * E := by
    calc
      _ ≤ eLpNorm (u • β) p Q := by
        apply eLpNorm_mono_ae (hFm.sub measurable_const).aestronglyMeasurable
        filter_upwards [] with x
        have e := Real.add_one_le_exp (-u * β x)
        change -u * β x + 1 ≤ F x at e
        change ‖F x-1‖ ≤ ‖u * β x‖
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (hFe x))]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu (hβn x))]
        linarith only [e]
      _ = _ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hu]
  have hh : eLpNorm (fun y ↦ (∫ x, F x ∂condDistrib id B Q y) -
      ∫ _x, (1 : ℝ) ∂condDistrib id B Q y) p O ≤ ENNReal.ofReal u * E :=
    (C173.condDistrib_integral_sub_eLpNorm_le hB hFi (integrable_const _) hp₁).trans hFerror
  have hk : condDistrib id B Q =ᵐ[O] scalarKernel G α κ T :=
    scalarKernel_condDistrib G hα hκ hT
  have hw : eLpNorm W p O ≤ ENNReal.ofReal u * E := by
    apply (eLpNorm_congr_ae ?_).le.trans hh
    filter_upwards [hk] with y hy
    change (∫ x, F x ∂scalarKernel G α κ T y) - 1 =
      (∫ x, F x ∂condDistrib id B Q y) - ∫ _x, (1 : ℝ) ∂condDistrib id B Q y
    rw [← hy]
    simp
  let a := D⁻¹
  have ha : 0 ≤ a := inv_nonneg.2 hd.le
  have heq : (fun y ↦ U y/D-1) = (a • W) + (fun _ ↦ a * (1-D)) := by
    funext y
    change U y/D-1 = D⁻¹ * (U y-1) + D⁻¹ * (1-D)
    field_simp [hd.ne']
    ring
  have hLeft : eLpNorm (a • W) p O ≤ ENNReal.ofReal 2 * (ENNReal.ofReal u * E) := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdInv) hw
  have hRight : eLpNorm (fun _ : ℝ ↦ a * (1-D)) p O ≤ ENNReal.ofReal (2 * (u * M)) := by
    rw [eLpNorm_const _ hp₀ hO, measure_univ, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hDeviation.1)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hdInv hDeviation.2 hDeviation.1 (by norm_num))
  have hbound : eLpNorm (fun y ↦ U y/D-1) p O ≤ ENNReal.ofReal (C * u) := by
    rw [heq]
    calc
      _ ≤ eLpNorm (a • W) p O + eLpNorm (fun _ : ℝ ↦ a * (1-D)) p O := eLpNorm_add_le hp₁
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal u * E) + ENNReal.ofReal (2 * (u * M)) :=
        add_le_add hLeft hRight
      _ = ENNReal.ofReal (C * u) := by
        rw [← ENNReal.ofReal_toReal hE.ne, ← ENNReal.ofReal_mul hu,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add (by
            positivity) (by positivity)]
        congr 1
        unfold C
        ring
  exact ⟨memLp_iff.2 (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

/-- A finite linear upper bound on a positive right chart forces the
extended-real error itself to tend to zero along the right limit. -/
theorem right_linear_chart_error_tendsto {e : ℝ → ℝ≥0∞} {δ C : ℝ}
    (hδ : 0 < δ) (h : ∀ u : ℝ, 0 < u → u ≤ δ → e u ≤ ENNReal.ofReal (C * u)) :
    Tendsto e (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (C * u))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ ↦ ENNReal.ofReal (C * u)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    have h0 := hc.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    change Tendsto _ _ (𝓝 (ENNReal.ofReal (C * 0))) at h0
    simpa only [mul_zero, ENNReal.ofReal_zero] using h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hU
  exact h u hu hU

/-- Both physical normalized densities tend to unity in measure as right
coupling tends to zero. No a priori density moment is assumed. -/
theorem normalized_scalar_quotient_tendstoInMeasure (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) :
    TendstoInMeasure (observedReference G α κ T)
      (fun u y ↦ (∫ x, Real.exp (-u * Call36.staticQuartic T x) ∂scalarKernel G α κ T y) /
        gibbsDenominator G α κ T u)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (fun _ ↦ 1) := by
  obtain ⟨δ, C, hδ, _, h⟩ := normalized_scalar_quotient_first_order G hα hκ hT 2 (by decide)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  apply right_linear_chart_error_tendsto (C := C) hδ
  intro u hu hU
  exact (h u hu.le hU).2

end C173.StaticEq30
