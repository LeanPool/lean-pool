/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyObservedActionJet
public import LeanPool.C173.C173HierarchyObservedJetCancellation
public import LeanPool.C173.C173NativeCommonObservation
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Native observed homogeneous weight and its probability normalization -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal

namespace C173.Hierarchy
open Pathwise RootDensity
open Call44 (native_shifted_kernel_eq_map continuous_shiftedPhysicalPath)

variable {U Ω Ω' : Type} [Fintype U] [DecidableEq U] [Nonempty U]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The unnormalized actual exponential action on the fixed physical segment. -/
def homogeneousActionWeight {H : ℝ≥0} (K : Matrix U U ℝ) (T u : ℝ) (x : StatePath U H) : ℝ :=
  Real.exp (-u * physicalActionA K T H (extendPath H.coe_nonneg x) -
    u ^ 2 * physicalActionB T H (extendPath H.coe_nonneg x))

/-- The actual conditional average of the unnormalized homogeneous action. -/
def homogeneousObservedWeight {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (u : ℝ) (y : Call34.BrightPath H) : ℝ :=
  ∫ x, homogeneousActionWeight (H := H) K T u x ∂
    Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y

/-- Exact common-type harmonic observed reference measure for a native graph path. -/
def homogeneousObservedLaw {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ} {u : U → ℝ}
    (R : GibbsQuarticPath P K u 0 T) : Measure (Call34.BrightPath H) :=
  (P.map (R.stateSegment H)).map Call34.observe

omit [DecidableEq U] [Nonempty U] in
private theorem homogeneous_actionWeight_measurable {H : ℝ≥0} (K : Matrix U U ℝ) (T u : ℝ) :
    Measurable (homogeneousActionWeight (H := H) K T u) := by
  obtain ⟨hA, hB⟩ := measurable_homogeneous_action K T H
  exact Real.continuous_exp.measurable.comp ((hA.const_mul _).sub (hB.const_mul _))

omit [DecidableEq U] [Nonempty U] [IsProbabilityMeasure P] in
/-- The physical unnormalized conditional expectation is Borel measurable
and nonnegative at every path, not merely at an arbitrary density version. -/
theorem homogeneous_observedWeight_measurable_nonneg {H : ℝ≥0}
    {K : Matrix U U ℝ} {T : ℝ} (R : GibbsQuarticPath P K 0 0 T) (u : ℝ) :
    Measurable (homogeneousObservedWeight (H := H) R u) ∧
      ∀ y, 0 ≤ homogeneousObservedWeight (H := H) R u y := by
  refine ⟨((homogeneous_actionWeight_measurable (H := H) K T
    u).stronglyMeasurable.integral_kernel).measurable, ?_⟩
  intro y
  exact integral_nonneg (fun _ ↦ Real.exp_nonneg _)

omit [DecidableEq U] [Nonempty U] in
private theorem native_shifted_prob {H : ℝ≥0} {K : Matrix U U ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (hH : 0 < H) (y : Call34.BrightPath H) :
    IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      R.stateSegment H)) y) := by
  have h := R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff h).2 inferInstance
  rw [native_shifted_kernel_eq_map K R hH y]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance

/-- Projection of the genuine one-sided homogeneous Taylor error, at order
zero. The base point is the constant probability density one. -/
theorem native_observedWeight_near_one (G : SimpleGraph U) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) (p : ℕ) (hp : p ≠ 0) :
    ∃ E : ℝ≥0∞, E < ⊤ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      eLpNorm (homogeneousObservedWeight (H := H) R u - 1) p (homogeneousObservedLaw R) ≤
        ENNReal.ofReal u * E := by
  obtain ⟨E, hE, h⟩ := hierarchy_harmonic_observed_action_jet_error G hα hκ hT R hiR hH 0 p hp
  refine ⟨E, hE, ?_⟩
  intro u hu hU
  have h₀ := h u hu hU
  have h₁ (y : Call34.BrightPath H) :
      (∫ x, physicalActionJet 0
        (physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x))
        (physicalActionB T H (extendPath H.coe_nonneg x)) u
        ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) = 1 := by
    let : IsProbabilityMeasure _ := native_shifted_prob R hH y
    simp only [physicalActionJet_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  let f := homogeneousObservedWeight (H := H) R u
  let Q := homogeneousObservedLaw (H := H) R
  have h₀' : eLpNorm (fun y ↦ f y - (∫ x, physicalActionJet 0
      (physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x))
      (physicalActionB T H (extendPath H.coe_nonneg x)) u
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y)) p Q ≤
      ENNReal.ofReal (u ^ (0 + 1 : ℕ)) * E := h₀
  change eLpNorm (fun y ↦ f y - 1) p Q ≤ ENNReal.ofReal u * E
  simpa only [h₁, Nat.zero_add, pow_one] using h₀'

/-- The actual target law is dominated by its own native harmonic
observation, with real density divided by its actual integral. No
normalization of a candidate limit is assumed. -/
theorem native_homogeneous_observed_quotient (G : SimpleGraph U) [DecidableRel G.Adj]
    {α κ T u : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H)
    (hI : Integrable (homogeneousObservedWeight (H := H) R u) (homogeneousObservedLaw R)) :
    let Q := homogeneousObservedLaw (H := H) R
    let f := homogeneousObservedWeight (H := H) R u
    let D := ∫ y, f y ∂Q
    0 < D ∧ homogeneousObservedLaw target = Q.withDensity (fun y ↦ ENNReal.ofReal (f y / D)) := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let Q' := homogeneousObservedLaw (H := H) target
  let K : U → U → ℝ := harmonicGraphMatrix G α κ
  let η := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H))
  let F := homogeneousActionWeight (H := H) K T u
  let f := homogeneousObservedWeight (H := H) R u
  let c := gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T
  let L (y : Call34.BrightPath H) := ∫⁻ x, ENNReal.ofReal (c * F x) ∂η y
  let : IsProbabilityMeasure Q' := by
    let : IsProbabilityMeasure (P'.map (target.stateSegment H)) :=
      (Measure.isProbabilityMeasure_map_iff (target.stateSegment_aemeasurable
        (NNReal.coe_pos.mpr hH))).2 inferInstance
    have hm : Measurable (Call34.observe (ι := U) (H := (H : ℝ))) :=
      (ContinuousMap.continuous_postcomp _).measurable
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hc : 0 ≤ c := div_nonneg (integral_nonneg (fun _ ↦ Real.exp_nonneg _))
    (integral_nonneg (fun _ ↦ Real.exp_nonneg _))
  have hLaw : Q' = Q.withDensity L := by
    have he := homogeneous_graph_observed_likelihood_shifted G hα hκ hu hT R hiR target hH
    change Q' = Q.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal
      (statePathWeight H.coe_nonneg K T u x) ∂η y) at he
    refine he.trans (congrArg (fun f ↦ Q.withDensity f) ?_)
    funext y
    apply lintegral_congr
    intro x
    exact congrArg ENNReal.ofReal (statePathWeight_eq_actionAB H.coe_nonneg K T u x)
  have hMass : (∫⁻ y, L y ∂Q) = 1 := by
    have h := congrArg (fun μ : Measure (Call34.BrightPath H) ↦ μ univ) hLaw
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hLm : Measurable L := (ENNReal.measurable_ofReal.comp
    ((homogeneous_actionWeight_measurable (H := H) K T u).const_mul c)).lintegral_kernel
  have hAf : ∀ᵐ y ∂Q, L y < ⊤ := ae_lt_top hLm (hMass ▸ ENNReal.one_ne_top)
  have hEq : L =ᵐ[Q] fun y ↦ ENNReal.ofReal (c * f y) := by
    filter_upwards [hAf] with y hy
    change L y = ENNReal.ofReal (c * (∫ x, F x ∂η y))
    have hpos (x : StatePath U H) : 0 ≤ c * F x := mul_nonneg hc (Real.exp_nonneg _)
    have hmeas : Measurable (fun x ↦ c * F x) :=
      (homogeneous_actionWeight_measurable (H := H) K T u).const_mul c
    rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hpos) hmeas.aestronglyMeasurable]
    exact (ENNReal.ofReal_toReal hy.ne).symm
  have hfpos := (homogeneous_observedWeight_measurable_nonneg (H := H) R u).2
  have hM : c * (∫ y, f y ∂Q) = 1 := by
    rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul c)
      (Eventually.of_forall (fun y ↦ mul_nonneg hc (hfpos y))), integral_const_mul] at hMass
    exact (ENNReal.ofReal_eq_one).1 hMass
  have hD : 0 < ∫ y, f y ∂Q := by
    by_contra H
    have := mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt H)
    linarith
  have hC : c = (∫ y, f y ∂Q)⁻¹ := (eq_inv_of_mul_eq_one_left hM)
  refine ⟨hD, hLaw.trans (withDensity_congr_ae (hEq.trans ?_))⟩
  exact Eventually.of_forall fun y ↦ by
    change ENNReal.ofReal (c * f y) = ENNReal.ofReal (f y / (∫ z, f z ∂Q))
    rw [hC, div_eq_inv_mul]

end C173.Hierarchy
