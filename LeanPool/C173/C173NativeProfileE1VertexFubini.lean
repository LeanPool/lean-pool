/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ActualVertices
public import LeanPool.C173.C173Call44NativeFubiniCandidate

/-! # Fubini for the original single-vertex endpoint and bulk clocks -/
@[expose] public section
noncomputable section

open Matrix MeasureTheory
open scoped NNReal
namespace C173.Call47
open Call40 Call44 Pathwise

/-- Exact native single-vertex Fubini, with all integrability discharged by
the physical Gaussian clock envelope from Call44. Endpoints are unit Diracs,
the bulk measure is the original closed-window Lebesgue clock. -/
theorem nativeProfile_vertexContribution_integral {ι : Type} {Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (y : Call34.BrightPath H) (k : VertexKind) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
    let ν := vertexTimeMeasure H k
    Integrable (fun x ↦ vertexContribution K T x k) μ ∧
    (∫ x, vertexContribution K T x k ∂μ) =
      vertexWeight T k * ∑ i, ∫ t, (∫ x, vertexValue K k i (x t) ∂μ) ∂ν := by
  classical
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  let ν := vertexTimeMeasure H k
  let _ : IsFiniteMeasure ν := vertex_time_finite H k
  let _ : IsProbabilityMeasure μ := by
    let Q := P.map (path.stateSegment H)
    let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
      (path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
    change IsProbabilityMeasure (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘
      path.stateSegment H)) y)
    rw [native_shifted_kernel_eq_map K path hH y]
    change IsProbabilityMeasure (Q.map (shiftedPhysicalPath y))
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_shiftedPhysicalPath y).measurable.aemeasurable).2 inferInstance
  let f (i : ι) (p : StatePath ι H × Horizon (H : ℝ)) := vertexValue K k i (p.1 p.2)
  have hI (i : ι) : Integrable (f i) (μ.prod ν) := by
    let k' : Fin 1 → VertexKind := fun _ ↦ k
    let i' : Fin 1 → ι := fun _ ↦ i
    have hf (x : StatePath ι H) (t : Horizon (H : ℝ)) :
        actionTupleProduct K k' i' x (fun _ ↦ t) = f i (x, t) := by
      rw [action_tuple_eq_vertex_prod, Fin.prod_univ_one]
    have hcont : Continuous (f i) := by
      have hc : Continuous (fun p : StatePath ι H × Horizon (H : ℝ) ↦
          (p.1, fun _ : Fin 1 ↦ p.2)) := continuous_fst.prodMk (continuous_pi fun _ ↦
            continuous_snd)
      exact ((continuous_action_tuple K k' i').comp hc).congr (fun p ↦ hf p.1 p.2)
    obtain ⟨B, hB⟩ := native_tuple_abs_moments_uniform K hK hT path hind hH y k' i' 1 one_ne_zero
    have hSec (t : Horizon (H : ℝ)) : Integrable (fun x ↦ f i (x, t)) μ := by
      have hc : Continuous (fun x : StatePath ι H ↦ f i (x, t)) :=
        hcont.comp (continuous_id.prodMk continuous_const)
      apply (integrable_norm_iff hc.aestronglyMeasurable).mp
      simpa only [pow_one, hf] using (hB (fun _ ↦ t)).1
    refine integrable_prod_of_uniform_sections _ hcont.aestronglyMeasurable B hSec ?_
    intro t
    simpa only [pow_one, hf] using (hB (fun _ ↦ t)).2
  have hL (i : ι) : Integrable (fun x ↦ ∫ t, vertexValue K k i (x t) ∂ν) μ :=
    (hI i).integral_prod_left
  let C := vertexWeight T k
  let g (i : ι) (x : StatePath ι H) : ℝ := ∫ t, f i (x, t) ∂ν
  change Integrable (fun x ↦ C * ∑ i, g i x) μ ∧
    (∫ x, C * ∑ i, g i x ∂μ) = C * ∑ i, ∫ t, (∫ x, f i (x, t) ∂μ) ∂ν
  have hL' (i : ι) : Integrable (g i) μ := hL i
  refine ⟨(integrable_finsetSum _ (fun i _ ↦ hL' i)).const_mul C, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hL' i)]
  apply congrArg (C * ·)
  exact Finset.sum_congr rfl (fun i _ ↦ integral_integral_swap (hI i))

end C173.Call47
