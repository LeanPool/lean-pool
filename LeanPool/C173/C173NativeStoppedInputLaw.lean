/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173GridEndpointArrays
public import LeanPool.C173.C173NativeStoppedL1Join
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # C173 Native Stopped Input Law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace C173

open Pathwise

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K : ι → ι → ℝ} {T : ℝ}

/-- The actual continuous corrected input under the stopped physical
density has precisely the native target realization's joint input law. -/
theorem native_stopped_input_hasLaw [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (path : GibbsQuarticPath P K 0 0 T) {a R u : ℝ}
    (target : GibbsQuarticPath P' K (fun _ ↦ u) 0 T)
    (ha : 0 < a) (hu : 0 ≤ u) (hR : 0 < R) (hT : 0 < T)
    (hco : ∀ x, a * radiusSq x ≤ quarticPotential 0 0 K x)
    {H : ℝ≥0} (hH : 0 < H) :
    HasLaw (fun w ↦ correctedInput path u (NNReal.coe_nonneg H) (radiusStop path R H w) w)
      (P'.map (target.horizonInput H))
      (P.withDensity (fun w ↦ ENNReal.ofReal (nativeStoppedWeight path u R H w))) := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  let t := uniformStopGrid H
  let n (m : ℕ) := m + 1
  let σ := Real.sqrt (2 * T)
  let q (m : ℕ) := Call21.gridDensity path u R H (t m) (n m)
  let r := nativeStoppedWeight path u R H
  let Q := P.withDensity (fun w ↦ ENNReal.ofReal (r w))
  let U (w : Ω) := correctedInput path u (NNReal.coe_nonneg H) (radiusStop path R H w) w
  let U' := target.horizonInput H
  have hq (m : ℕ) := Call21.gridDensity_finite_measurable path u R H (t m) (n m)
  have hL := Call21.native_stopped_L1 path (R := R) (τ := (H : ℝ)) ha hT hu hR hH' hco
    (n := n) (t := t) (fun m ↦ uniformStopGrid_strictMono hH m)
    (fun m ↦ uniformStopGrid_zero H m) (fun m ↦ by simp [n, t])
    (uniformStopMesh_nonneg H) (fun m j _ ↦ le_of_eq (uniformStopGrid_step H m j))
    (uniformStopMesh_tendsto H)
  obtain ⟨hr, hfi, hL1, hmean, hmass⟩ := hL
  let : IsProbabilityMeasure Q := ⟨hmass⟩
  have hU : AEMeasurable U P := correctedInput_aemeasurable path u hH'
    (radiusStop_aemeasurable path R hH)
  have hUQ : AEMeasurable U Q := hU.mono_ac (withDensity_absolutelyContinuous _ _)
  have hU' : AEMeasurable U' P' :=
    target.initial.aemeasurable.prodMk (target.forcingSegment_aemeasurable hH')
  let : Nonempty (Horizon H) := ⟨⟨0, le_rfl, NNReal.coe_nonneg H⟩⟩
  let d := denseSeq (Horizon H)
  have hd : DenseRange d := denseRange_denseSeq _
  change HasLaw U (P'.map U') Q
  apply Call22.graphInput_hasLaw_of_dense_cylinders d hd hUQ
  intro J
  let enc (x : Call22.GraphInput ι H) := J.restrict (Call22.denseInputCode d x)
  have henc : Measurable enc :=
    (Finset.measurable_restrict J).comp (Call22.measurable_denseInputCode d)
  change Q.map (enc ∘ U) = (P'.map U').map enc
  rw [AEMeasurable.map_map_of_aemeasurable henc.aemeasurable hU']
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map (henc.comp_aemeasurable hUQ) φ.continuous.aestronglyMeasurable,
    integral_map (henc.comp_aemeasurable hU') φ.continuous.aestronglyMeasurable]
  let Θ (m j : ℕ) := Call11.stoppedHeight path u R H (t m j) (t m j).coe_nonneg
  let V (m j : ℕ) := t m (j + 1)-t m j
  let A (m : ℕ) := gridArray (path.state 0) (V m) (Θ m)
    (fun j ↦ Call01.rawIncrement path (t m j) (t m (j + 1))) (n m)
  let A' (m : ℕ) := gridArray (target.state 0) (V m) (fun _ _ ↦ 0)
    (fun j ↦ Call01.rawIncrement target (t m j) (t m (j + 1))) (n m)
  let e (m : ℕ) := sampleGridCode (ι := ι) d J σ (t m) (n m)
  let F (m : ℕ) (w : Ω) := φ (e m (A m w))
  let F' (m : ℕ) (w : Ω') := φ (e m (A' m w))
  let G (w : Ω) := φ (enc (U w))
  let G' (w : Ω') := φ (enc (U' w))
  have hθ (m j : ℕ) : AEMeasurable (Θ m j) P :=
    ((Call11.measurable_stoppedHeight path (t m j).coe_nonneg).mono
      (path.past_le _ (t m j).coe_nonneg) le_rfl).aemeasurable
  have hA (m : ℕ) : AEMeasurable (A m) P := gridArray_aemeasurable path (hθ m) (n m)
  have hA' (m : ℕ) : AEMeasurable (A' m) P' :=
    gridArray_aemeasurable target (fun _ ↦ aemeasurable_const) (n m)
  have he (m : ℕ) : Measurable (e m) := measurable_sampleGridCode d J σ (t m) (n m)
  have hF (m : ℕ) : AEStronglyMeasurable (F m) P :=
    (φ.continuous.measurable.comp_aemeasurable ((he m).comp_aemeasurable (hA
      m))).aestronglyMeasurable
  have hF' (m : ℕ) : AEStronglyMeasurable (F' m) P' :=
    (φ.continuous.measurable.comp_aemeasurable ((he m).comp_aemeasurable (hA'
      m))).aestronglyMeasurable
  have hconv : ∀ᵐ w ∂P, Tendsto (fun m ↦ F m w) atTop (𝓝 (G w)) :=
    (native_reference_gridCode_ae_tendsto path u R hT hH d J).mono
      (fun _ h ↦ (φ.continuous.tendsto _).comp h)
  have hconv' : ∀ᵐ w ∂P', Tendsto (fun m ↦ F' m w) atTop (𝓝 (G' w)) :=
    (native_target_gridCode_ae_tendsto target hH d J).mono
      (fun _ h ↦ (φ.continuous.tendsto _).comp h)
  have hpos : ∀ᵐ w ∂P, 0 ≤ r w := by
    apply Eventually.of_forall
    intro w
    have hn (g : ι → ℝ) : 0 ≤ gibbsNormalizer g 0 K T :=
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    exact mul_nonneg (div_nonneg (hn _) (hn _)) (Real.exp_nonneg _)
  have hRef := Call21.bounded_withDensity_transfer (fun m ↦ (hq m).2)
    (fun m ↦ Eventually.of_forall (hq m).1) hfi (memLp_one_iff_integrable.mp
      (hr.mono_exponent (by norm_num)))
    hpos hL1 hF (fun m ↦ Eventually.of_forall fun w ↦ φ.norm_coe_le_norm _) hconv
  have hTar := tendsto_integral_of_dominated_convergence (μ := P') (fun _ ↦ ‖φ‖)
    hF' (integrable_const _) (fun m ↦ Eventually.of_forall fun w ↦ φ.norm_coe_le_norm _) hconv'
  have hsame (m : ℕ) : (∫ w, F m w ∂(P.withDensity (q m))) = ∫ w, F' m w ∂P' := by
    have hm := stopped_grid_array_law_eq_target path (R := R) (H := (H : ℝ)) ha hT hu hco target
      (uniformStopGrid_strictMono hH m) (uniformStopGrid_zero H m) (n m)
    change (P.withDensity (q m)).map (A m) = P'.map (A' m) at hm
    have hfd : AEMeasurable (A m) (P.withDensity (q m)) :=
      (hA m).mono_ac (withDensity_absolutelyContinuous _ _)
    have hv : Measurable (fun z ↦ φ (e m z)) :=
      φ.continuous.measurable.comp (he m)
    calc
      _ = ∫ z, φ (e m z) ∂((P.withDensity (q m)).map (A m)) :=
        (integral_map hfd hv.aestronglyMeasurable).symm
      _ = ∫ z, φ (e m z) ∂(P'.map (A' m)) := by rw [hm]
      _ = _ := integral_map (hA' m) hv.aestronglyMeasurable
  have hRef0 : Tendsto (fun m ↦ ∫ w, F m w ∂(P.withDensity (q m))) atTop (𝓝 (∫ w, G w ∂Q)) :=
    hRef
  have hRef' : Tendsto (fun m ↦ ∫ w, F' m w ∂P') atTop (𝓝 (∫ w, G w ∂Q)) :=
    hRef0.congr' (Eventually.of_forall hsame)
  exact tendsto_nhds_unique hRef' hTar

end
end C173
