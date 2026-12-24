/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.DiscreteHeat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Weighted square integrability and convergence on the tagged observation space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem heatTail_factorL2_measurable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : ℝ → X → ℝ} (hf : Measurable (fun w : ℝ × X => f w.1 w.2)) :
    Measurable (fun z => factorL2 μ (f z)) :=
  Real.continuous_sqrt.measurable.comp ((hf.pow_const
    2).stronglyMeasurable.integral_prod_right').measurable

private theorem heatTail_factorL2_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : factorL2 μ f ^ 2 = ∫ u, f u ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private noncomputable def heatTail_envelope {m : ℕ} (C z : ℝ) (u : Fin m × ℝ) : ℝ :=
  C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2)

private theorem heatTail_envelope_integrable_full (m : ℕ) (C z : ℝ) :
    Integrable (heatTail_envelope (m := m) C z) (Measure.count.prod volume) := by
  have h := (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable
    integrable_inv_one_add_sq
  have h' : Integrable (fun x : ℝ => (1 + (x - z) ^ 2)⁻¹) := by
    change Integrable ((fun x : ℝ => (1 + x ^ 2)⁻¹) ∘ (fun x => x + -z)) at h
    simpa only [Function.comp_def, sub_eq_add_neg] using h
  have hc : Integrable (fun _ : Fin m => C / (1 + z ^ 2)) Measure.count := integrable_const _
  change Integrable (fun u : Fin m × ℝ => C / (1 + z ^ 2) / (1 + (u.2 - z) ^ 2))
    (Measure.count.prod volume)
  simpa only [div_eq_mul_inv] using hc.mul_prod h'

private theorem heatTail_envelope_integrable {m : ℕ} (b : Fin m → ℝ) (C z : ℝ) :
    Integrable (heatTail_envelope C z) (fredholmMeasure b) :=
  (heatTail_envelope_integrable_full m C z).mono_measure Measure.restrict_le_self

private theorem heatTail_envelope_integral {m : ℕ} (b : Fin m → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (z : ℝ) :
    (∫ u, heatTail_envelope C z u ∂fredholmMeasure b) ≤
      ((m : ℝ) * C * (∫ x : ℝ, (1 + x ^ 2)⁻¹)) * (1 + z ^ 2)⁻¹ := by
  have he (u : Fin m × ℝ) : 0 ≤ heatTail_envelope C z u := by
    unfold heatTail_envelope
    positivity
  apply le_trans (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he)
    (heatTail_envelope_integrable_full m C z))
  change (∫ u, (C / (1 + z ^ 2)) * (1 + (u.2 - z) ^ 2)⁻¹ ∂((Measure.count : Measure (Fin m)).prod
    volume)) ≤ _
  rw [integral_prod_mul (fun _ : Fin m => C / (1 + z ^ 2))
    (fun x : ℝ => (1 + (x - z) ^ 2)⁻¹), show (∫ x : ℝ, (1 + (x - z) ^ 2)⁻¹) = ∫ x : ℝ, (1 + x ^ 2)⁻¹
      by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) (-z)]
  have hc : (Measure.count : Measure (Fin m)).real univ = m := by
    simp [measureReal_def]
  rw [integral_const, hc, smul_eq_mul, div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- Square-integrability and uniform `L²` bounds for discrete and continuum heat factors. -/
structure HeatTailL2Control {m : ℕ} (b : Fin m → ℝ)
    (F : TASEP.Positive → ℝ → Fin m × ℝ → ℝ) (f : ℝ → Fin m × ℝ → ℝ) : Prop where
  continuum : Integrable (fun z => factorL2 (fredholmMeasure b) (f z) ^ 2)
  discrete : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in positiveAtZero,
    Integrable (fun z => factorL2 (fredholmMeasure b) (F ε z) ^ 2) ∧
    (∫ z, factorL2 (fredholmMeasure b) (F ε z) ^ 2) ≤ K ∧
    Integrable (fun z => factorL2 (fredholmMeasure b) (F ε z - f z) ^ 2)
  limit : Tendsto (fun ε => ∫ z, factorL2 (fredholmMeasure b) (F ε z - f z) ^ 2)
    positiveAtZero (𝓝 0)

private theorem heatTail_control_of_bound {m : ℕ} (b : Fin m → ℝ)
    (F : TASEP.Positive → ℝ → Fin m × ℝ → ℝ) (f : ℝ → Fin m × ℝ → ℝ)
    (hF : ∀ ε, Measurable (fun w : ℝ × (Fin m × ℝ) => F ε w.1 w.2))
    (hf : Measurable (fun w : ℝ × (Fin m × ℝ) => f w.1 w.2))
    (hlim : ∀ z u, Tendsto (fun ε => F ε z u) positiveAtZero (𝓝 (f z u)))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ ε in positiveAtZero, ∀ z u, (F ε z u) ^ 2 ≤ heatTail_envelope C z u) :
    HeatTailL2Control b F f := by
  let μ := fredholmMeasure b
  let _ : SigmaFinite μ := Fredholm.sigmaFinite_fredholmMeasure b
  let _ : positiveAtZero.IsCountablyGenerated := by unfold positiveAtZero; infer_instance
  let _ : positiveAtZero.NeBot := by
    unfold positiveAtZero TASEP.Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  let g : ℝ → ℝ := fun z =>
    ((m : ℝ) * C * (∫ x : ℝ, (1 + x ^ 2)⁻¹)) * (1 + z ^ 2)⁻¹
  let E := fun ε z => F ε z - f z
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have hdiffm (ε : TASEP.Positive) : Measurable (fun w : ℝ × (Fin m × ℝ) => E ε w.1 w.2) :=
    (hF ε).sub hf
  have hfc (z : ℝ) (u : Fin m × ℝ) : f z u ^ 2 ≤ heatTail_envelope C z u := by
    exact le_of_tendsto ((hlim z u).pow 2) (hbound.mono fun ε he => he z u)
  have he : ∀ᶠ ε in positiveAtZero, ∀ z u, (E ε z u) ^ 2 ≤ 4 * heatTail_envelope C z u := by
    filter_upwards [hbound] with ε hε z u
    change (F ε z u - f z u) ^ 2 ≤ _
    nlinarith only [hε z u, hfc z u, sq_nonneg (F ε z u + f z u)]
  have hinner (G : ℝ → Fin m × ℝ → ℝ)
      (hm : Measurable (fun w : ℝ × (Fin m × ℝ) => G w.1 w.2))
      (D : ℝ) (hD : 0 ≤ D)
      (hb : ∀ z u, G z u ^ 2 ≤ D * heatTail_envelope C z u) (z : ℝ) :
      Integrable (fun u => G z u ^ 2) μ ∧ factorL2 μ (G z) ^ 2 ≤ D * g z := by
    have hmz : Measurable (G z) := hm.comp (measurable_const.prodMk measurable_id)
    have hz := (heatTail_envelope_integrable b C z).const_mul D
    have hn (u : Fin m × ℝ) : ‖G z u ^ 2‖ ≤ D * heatTail_envelope C z u := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb z u
    have hi := hz.mono' (hmz.pow_const 2).aestronglyMeasurable (Eventually.of_forall hn)
    refine ⟨hi, ?_⟩
    rw [heatTail_factorL2_sq]
    calc
      _ ≤ ∫ u, D * heatTail_envelope C z u ∂μ :=
        integral_mono hi hz (hb z)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (heatTail_envelope_integral b hC z) hD
  have houter (G : ℝ → Fin m × ℝ → ℝ)
      (hm : Measurable (fun w : ℝ × (Fin m × ℝ) => G w.1 w.2))
      (D : ℝ) (hD : 0 ≤ D) (hb : ∀ z u, G z u ^ 2 ≤ D * heatTail_envelope C z u) :
      Integrable (fun z => factorL2 μ (G z) ^ 2) :=
    (hg.const_mul D).mono' ((heatTail_factorL2_measurable μ hm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hinner G hm D hD hb z).2)
  have hlim_section (z : ℝ) : Tendsto (fun ε => factorL2 μ (E ε z) ^ 2) positiveAtZero (𝓝 0) := by
    simp_rw [heatTail_factorL2_sq]
    have hm : ∀ᶠ ε in positiveAtZero, AEStronglyMeasurable (fun u => E ε z u ^ 2) μ :=
      Eventually.of_forall fun ε =>
        (((hdiffm ε).comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
    have hb : ∀ᶠ ε in positiveAtZero, ∀ᵐ u ∂μ, ‖E ε z u ^ 2‖ ≤ 4 * heatTail_envelope C z u :=
      he.mono fun ε hε => Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hε z u
    have hl : ∀ᵐ u ∂μ, Tendsto (fun ε => E ε z u ^ 2) positiveAtZero (𝓝 (0 : ℝ)) :=
      Eventually.of_forall fun u => by
        have hc : Tendsto (fun _ : TASEP.Positive => f z u) positiveAtZero (𝓝 (f z u)) :=
          tendsto_const_nhds
        simpa only [E, Pi.sub_apply, sub_self, zero_pow (by decide : 2 ≠ 0)] using
          ((hlim z u).sub hc).pow 2
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence _
      hm hb ((heatTail_envelope_integrable b C z).const_mul 4) hl
  have hfn : ∀ z u, f z u ^ 2 ≤ 1 * heatTail_envelope C z u :=
    fun z u => by simpa only [one_mul] using hfc z u
  have hK : 0 ≤ ∫ z, g z := integral_nonneg fun z => by
    unfold g
    apply mul_nonneg _ (by positivity)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (integral_nonneg fun _ => by positivity)
  refine ⟨houter f hf 1 zero_le_one hfn, ⟨∫ z, g z, hK, ?_⟩, ?_⟩
  · filter_upwards [hbound, he] with ε hε he'
    have hFn : ∀ z u, F ε z u ^ 2 ≤ 1 * heatTail_envelope C z u :=
      fun z u => by simpa only [one_mul] using hε z u
    have hFi := houter (F ε) (hF ε) 1 zero_le_one hFn
    exact ⟨hFi, integral_mono hFi hg (fun z => by simpa only [one_mul] using
      (hinner (F ε) (hF ε) 1 zero_le_one hFn z).2),
      houter (E ε) (hdiffm ε) 4 (by norm_num) he'⟩
  · refine (show Tendsto (fun ε => ∫ z, factorL2 μ (E ε z) ^ 2) positiveAtZero
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) from ?_).trans (by rw [integral_zero])
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 4 * g z)
      (Eventually.of_forall fun ε =>
        ((heatTail_factorL2_measurable μ (hdiffm ε)).pow_const 2).aestronglyMeasurable)
      (he.mono fun ε hε => Eventually.of_forall fun z => ?_) (hg.const_mul 4)
      (Eventually.of_forall hlim_section)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hinner (E ε) (hdiffm ε) 4 (by norm_num) hε z).2

theorem heatTail_L2_halves {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    HeatTailL2Control b (fun ε z => (discreteHeatFactors h ε r ξ b i j z).1)
        (fun z => (continuumHeatFactors ξ i j z).1) ∧
      HeatTailL2Control b (fun ε z => (discreteHeatFactors h ε r ξ b i j z).2)
        (fun z => (continuumHeatFactors ξ i j z).2) := by
  obtain ⟨C, hC, hbound⟩ := heatTail_discrete_sq_bound h r ξ b i j
  have H := heatTail_continuum_measurable ξ i j
  exact ⟨heatTail_control_of_bound b _ _ (fun ε => (heatTail_discrete_measurable h ε r ξ b i j).1)
    H.1 (fun z u => (heatTail_discrete_tendsto h r ξ b i j z u).1)
    hC.le (hbound.mono fun ε he z u => (he z u).1),
    heatTail_control_of_bound b _ _ (fun ε => (heatTail_discrete_measurable h ε r ξ b i j).2)
    H.2 (fun z u => (heatTail_discrete_tendsto h r ξ b i j z u).2)
    hC.le (hbound.mono fun ε he z u => (he z u).2)⟩

theorem tendsto_heatFactors_L2 {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    let μ := fredholmMeasure b
    let A := fun ε z => (discreteHeatFactors h ε r ξ b i j z).1
    let B := fun ε z => (discreteHeatFactors h ε r ξ b i j z).2
    let a := fun z => (continuumHeatFactors ξ i j z).1
    let c := fun z => (continuumHeatFactors ξ i j z).2
    let error := fun ε z =>
      factorL2 μ (A ε z - a z) ^ 2 + factorL2 μ (B ε z - c z) ^ 2
    (∀ᶠ ε in positiveAtZero, Integrable (error ε)) ∧
    Tendsto (fun ε => ∫ z, error ε z) positiveAtZero (𝓝 0) := by
  dsimp only
  obtain ⟨L, R⟩ := heatTail_L2_halves h r ξ b i j
  obtain ⟨_, _, hL⟩ := L.discrete
  obtain ⟨_, _, hR⟩ := R.discrete
  have heL := hL.mono fun _ he => he.2.2
  have heR := hR.mono fun _ he => he.2.2
  refine ⟨heL.and heR |>.mono (fun _ he => he.1.add he.2), ?_⟩
  have ht := L.limit.add R.limit
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [heL, heR] with ε hεL hεR
  exact (integral_add hεL hεR).symm

end KPZDirectedLandscape.KPZFixedPoint
