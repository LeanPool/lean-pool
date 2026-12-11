/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call44NativeFubiniCandidate
public import LeanPool.C173.C173HierarchyRegularTuple
import Mathlib.Tactic.NormNum

/-! Theorem 4: integrate the exact common conditional tuple integrands
against their original product clocks and take the literal signed, ordered
A^r B^s expansion. -/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace C173.Hierarchy
open Call04 Call40 Call44 Pathwise
open RootDensity (harmonicGraphMatrix)

variable {U V Ω Ω' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private theorem integrate_finite_words {A E : Type*} [MeasurableSpace E] (μ : Measure E)
    (w : List A) (f : A → E → ℝ) (hf : ∀ a ∈ w, Integrable (f a) μ) :
    Integrable (fun x ↦ (w.map (fun a ↦ f a x)).sum) μ ∧
      (∫ x, (w.map (fun a ↦ f a x)).sum ∂μ) =
        (w.map (fun a ↦ ∫ x, f a x ∂μ)).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hA := hf a (by simp)
    obtain ⟨hI, hE⟩ := ih (fun b hb ↦ hf b (by simp [hb]))
    constructor
    · have h := hA.add hI
      change Integrable (fun x ↦ f a x + (w.map (fun b ↦ f b x)).sum) μ at h
      simpa only [List.map_cons, List.sum_cons] using h
    · simp only [List.map_cons, List.sum_cons]
      rw [integral_add hA hI, hE]

private theorem native_tuple_joint_integrable
    (K : Matrix U U ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (R : GibbsQuarticPath P K 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (kind : Fin c → VertexKind) (site : Fin c → U) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let ν := tupleTimeMeasure H kind
    Integrable (Function.uncurry (actionTupleProduct K kind site)) (μ.prod ν) := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let ν := tupleTimeMeasure H kind
  let _ : IsFiniteMeasure ν := tuple_time_finite H kind
  let _ : IsProbabilityMeasure μ := by
    let Q := P.map (R.stateSegment H)
    let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
    change IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      R.stateSegment H)) y)
    rw [native_shifted_kernel_eq_map K R hH y]
    change IsProbabilityMeasure (Q.map (shiftedPhysicalPath y))
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  obtain ⟨B, hB⟩ := native_tuple_abs_moments_uniform K hK hT R hiR hH y kind site 1 one_ne_zero
  have hI (t : Fin c → Horizon (H : ℝ)) :
      Integrable (fun x ↦ actionTupleProduct K kind site x t) μ := by
    have hn : Continuous (fun x : StatePath U H ↦ actionTupleProduct K kind site x t) :=
      (continuous_action_tuple K kind site).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : StatePath U H ↦ t)))
    exact (integrable_norm_iff hn.aestronglyMeasurable).mp
      (by simpa only [pow_one] using (hB t).1)
  change Integrable (Function.uncurry (actionTupleProduct K kind site)) (μ.prod ν)
  exact integrable_prod_of_uniform_sections _ (continuous_action_tuple K kind
    site).aestronglyMeasurable
    B hI (fun t ↦ by
      change (∫ x, ‖actionTupleProduct K kind site x t‖
        ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) ≤ B
      simpa only [pow_one] using (hB t).2)

private theorem vertexWeight_eq_hierarchyVertexWeight (T : ℝ) (k : VertexKind) :
    vertexWeight T k = hierarchyVertexWeight T k := by cases k <;> rfl

private theorem tupleProduct_eq_hierarchyProduct {c : ℕ} {H : ℝ} (K : Matrix U U ℝ)
    (kind : Fin c → VertexKind) (site : Fin c → U) (x : StatePath U H)
    (t : Fin c → Horizon H) :
    actionTupleProduct K kind site x t =
      Call29.occurrenceProduct (hierarchyLegs K site t x) (tupleLegs kind) := rfl

private theorem native_tuple_integral_reorder
    (K : Matrix U U ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (R : GibbsQuarticPath P K 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H)
    {c : ℕ} (kind : Fin c → VertexKind) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let ν := tupleTimeMeasure H kind
    let I := fun x ↦ (∏ a, vertexWeight T (kind a)) *
      ∑ site : Fin c → U, ∫ t, actionTupleProduct K kind site x t ∂ν
    Integrable I μ ∧ (∫ x, I x ∂μ) =
      ∫ t, hierarchyTupleIntegrand K T μ kind t ∂ν := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let ν := tupleTimeMeasure H kind
  let C := ∏ a, vertexWeight T (kind a)
  let _ : IsFiniteMeasure ν := tuple_time_finite H kind
  let _ : IsProbabilityMeasure μ := by
    let Q := P.map (R.stateSegment H)
    let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
    change IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      R.stateSegment H)) y)
    rw [native_shifted_kernel_eq_map K R hH y]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  have hj (site : Fin c → U) : Integrable (Function.uncurry (actionTupleProduct K kind
    site)) (μ.prod ν) :=
    native_tuple_joint_integrable K hK hT R hiR hH y kind site
  have hs (site : Fin c → U) :
      Integrable (fun x ↦ ∫ t, actionTupleProduct K kind site x t ∂ν) μ := (hj
        site).integral_prod_left
  have ht (site : Fin c → U) :
      Integrable (fun t ↦ ∫ x, actionTupleProduct K kind site x t ∂μ) ν := (hj
        site).integral_prod_right
  refine ⟨(integrable_finsetSum _ (fun site _ ↦ hs site)).const_mul C, ?_⟩
  change (∫ x, C * ∑ site : Fin c → U, ∫ t, actionTupleProduct K kind site x t ∂ν ∂μ) = _
  rw [integral_const_mul, integral_finsetSum _ (fun site _ ↦ hs site)]
  have hswap (site : Fin c → U) :
      (∫ x, (∫ t, actionTupleProduct K kind site x t ∂ν) ∂μ) =
        ∫ t, (∫ x, actionTupleProduct K kind site x t ∂μ) ∂ν := integral_integral_swap (hj site)
  simp_rw [hswap]
  rw [← integral_finsetSum _ (fun site _ ↦ ht site), ← integral_const_mul]
  unfold hierarchyTupleIntegrand
  simp only [C, vertexWeight_eq_hierarchyVertexWeight, tupleProduct_eq_hierarchyProduct]
  rfl

/-- Actual literal conditional mixed-action powers equal the integrated
ordered tuple expansion, with their original physical clocks. -/
theorem native_mixed_action_integral_words
    (K : Matrix U U ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (R : GibbsQuarticPath P K 0 0 T) (hiR : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) (r s : ℕ) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
    let F := fun x ↦ (physicalActionA K T H (extendPath H.coe_nonneg x)) ^ r *
      (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
    Integrable F μ ∧ (∫ x, F x ∂μ) =
      ((words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)).map
        (fun w ↦ ∫ t, hierarchyTupleIntegrand K T μ w.get t ∂tupleTimeMeasure H w.get)).sum := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y
  let wl := words (List.replicate r linearKinds ++ List.replicate s quadraticKinds)
  let f (w : List VertexKind) (x : StatePath U H) :=
    (∏ a : Fin w.length, vertexWeight T (w.get a)) *
      ∑ site : Fin w.length → U, ∫ t, actionTupleProduct K w.get site x t ∂tupleTimeMeasure H w.get
  have hf (w : List VertexKind) :=
    native_tuple_integral_reorder K hK hT R hiR hH y w.get
  have hExp (x : StatePath U H) :
      (physicalActionA K T H (extendPath H.coe_nonneg x)) ^ r *
        (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s = (wl.map (fun w ↦ f w x)).sum :=
    physical_mixed_action_tuple_expansion K hT x r s
  obtain ⟨hI, hE⟩ := integrate_finite_words μ wl f (fun w _ ↦ (hf w).1)
  simp_rw [hExp]
  refine ⟨hI, hE.trans ?_⟩
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact (hf w).2

variable [Nonempty U] [Nonempty V]

/-- Actual integrated conditional mixed action moments cancel through the
frozen order bound, on the original graph laws and on the same physical
endpoint and bulk clocks. No conditional covariance or Fubini premise. -/
theorem native_regular_hierarchy_mixed_action_cancel {r s w0 : ℕ}
    (hw : 2 ≤ w0) (ho : r + 2 * s ≤ w0 + 1)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd' : G'.IsRegularOfDegree d)
    (hSize : Fintype.card U = Fintype.card V) (ha : Agree G.Adj G'.Adj w0)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) :
    (∫ x, (physicalActionA (harmonicGraphMatrix G α κ) T H (extendPath H.coe_nonneg x)) ^ r *
      (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
      ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) =
    ∫ x, (physicalActionA (harmonicGraphMatrix G' α κ) T H (extendPath H.coe_nonneg x)) ^ r *
      (physicalActionB T H (extendPath H.coe_nonneg x)) ^ s
      ∂Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ S.stateSegment H)) y := by
  have hR := (native_mixed_action_integral_words _ (RootDensity.harmonicGraphMatrix_posDef G hα hκ)
    hT R hiR hH y r s).2
  have hS := (native_mixed_action_integral_words _ (RootDensity.harmonicGraphMatrix_posDef G' hα hκ)
    hT S hiS hH y r s).2
  rw [hR, hS]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word hword
  have hlen := mixed_action_words_length r s word hword
  have hOrd : word.length + 2 * 0 ≤ w0 + 1 := by omega
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ native_regular_hierarchy_tuple_cancel (s := 0) hw hOrd
    G G' hd hd' hSize ha hα hκ hT R S hiR hiS hH y word.get t

end C173.Hierarchy
