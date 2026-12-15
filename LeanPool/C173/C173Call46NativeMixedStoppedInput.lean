/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeCorrectedDate
public import LeanPool.C173.C173Call45NativeMixedL1
public import LeanPool.C173.C173NativeStoppedInputLaw
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # Joint mixed stopped input law on the original continuous horizon -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace C173.Call46
open Pathwise
open Call45
open RootDensity (harmonicGraphMatrix)
variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The joint corrected input retains the original time-zero state and the
actual corrected continuous forcing, not a surrogate diffusion. -/
def mixedCorrectedInput (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R H : ℝ) (w : Ω) : Call22.GraphInput ι H :=
  (path.state 0 w, GibbsQuarticPath.segment H (mixedCorrectedForce path K u R H) w)

private theorem mixed_force_continuousOn (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R H : ℝ) (hH : 0 ≤ H) (w : Ω)
    (hc : ContinuousOn (fun v ↦ path.state v w) (Icc 0 H))
    (hn : ContinuousOn (additiveNoise path.noise T w) (Icc 0 H)) :
    ContinuousOn (mixedCorrectedForce path K u R H w) (Icc 0 H) := by
  let ρ := radiusStop path R H w
  have hρ := radiusStop_mem_Icc path hH (R := R) w
  have hclip : MapsTo (fun s : ℝ ↦ min ρ s) (Icc 0 H) (Icc 0 H) :=
    fun _ hs ↦ ⟨le_min hρ.1 hs.1, (min_le_left _ _).trans hρ.2⟩
  apply continuousOn_pi.2
  intro i
  let f (v : ℝ) := extraForce K₀ K u (path.state v w) i
  have hf : ContinuousOn f (Icc 0 H) := by
    have h : Continuous (fun x : ι → ℝ ↦ extraForce K₀ K u x i) := by
      unfold extraForce Call33.deltaForce
      fun_prop
    exact h.comp_continuousOn hc
  have hi : IntervalIntegrable f volume 0 H := hf.intervalIntegrable_of_Icc hH
  have hp : ContinuousOn (fun s ↦ ∫ v in 0..s, f v) (Icc 0 H) := by
    have hs : (0 : ℝ) ∈ uIcc 0 H := left_mem_uIcc
    simpa only [uIcc_of_le hH] using intervalIntegral.continuousOn_primitive_interval' hi hs
  have hclipCont : Continuous (fun s : ℝ ↦ min ρ s) :=
    Continuous.min continuous_const continuous_id
  exact ((continuous_apply i).comp_continuousOn hn).add
    (hp.comp hclipCont.continuousOn hclip)

private theorem mixed_array_gridArray (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R H : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    nativeInputArray path K u R H t n w =
      gridArray (path.state 0) (fun j ↦ t (j + 1)-t j)
        (fun j ↦ Call33.mixedStoppedHeight path K u R H (t j) (t j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n w := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp only [nativeInputArray, Fin.cases_zero, gridArray, Fin.cons_zero]
  · simp only [nativeInputArray, Fin.cases_succ, gridArray, Fin.cons_succ, mixedCorrectedIncrement]

private theorem target_array_gridArray (K : ι → ι → ℝ) (u : ℝ)
    (target : GibbsQuarticPath P' K (fun _ ↦ u) 0 T) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω') :
    targetRawInputArray target t n w =
      gridArray (target.state 0) (fun j ↦ t (j + 1)-t j) (fun _ _ ↦ 0)
        (fun j ↦ Call01.rawIncrement target (t j) (t (j + 1))) n w := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp only [targetRawInputArray, Fin.cases_zero, gridArray, Fin.cons_zero]
  · simp only [targetRawInputArray, Fin.cases_succ, gridArray, Fin.cons_succ]
    funext i
    simp only [Call01.correct, Pi.zero_apply, mul_zero, sub_zero]

private theorem native_mixed_sample_ae_tendsto (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R : ℝ) {H : ℝ≥0} (hH : 0 < H) (s : Horizon H) :
    ∀ᵐ w ∂P, Tendsto (fun a ↦ sampleGridArray (Real.sqrt (2 * T)) (uniformStopGrid H a)
      (a + 1) s (nativeInputArray path K u R H (uniformStopGrid H a) (a + 1) w)) atTop
      (𝓝 ((mixedCorrectedInput path K u R H w).2 s)) := by
  let t := uniformStopGrid H
  let n (a : ℕ) := a + 1
  let m (a : ℕ) := gridTimePrefix (t a) (n a) s
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (path.brownian i).eval_zero_ae_eq_zero
  have hspec (a : ℕ) := gridTimePrefix_spec s.property (uniformStopMesh_nonneg H a)
    (uniformStopGrid_strictMono hH a).monotone
    (by simp [t] : (t a 0 : ℝ) = 0) (by simp [t, n] : (t a (n a) : ℝ) = H)
    (fun j _ ↦ le_of_eq (uniformStopGrid_step H a j))
  filter_upwards [path.pathwise H hH', hz] with w hw hw0
  have hshift : ContinuousOn (path.shifted w) (Icc 0 H) :=
    continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 H) := hshift.add hw.1
  have hcont := mixed_force_continuousOn path K u R H H.coe_nonneg w hc hw.1
  have hcont' : Continuous (fun t : Horizon (H : ℝ) ↦
      mixedCorrectedForce path K u R H w (t : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have heval : (mixedCorrectedInput path K u R H w).2 s = mixedCorrectedForce path K u R H w s := by
    simp only [mixedCorrectedInput, GibbsQuarticPath.segment, dite_eq_left hcont',
      ContinuousMap.coe_mk]
  rw [heval, tendsto_pi_nhds]
  intro i
  have heq (a : ℕ) := sampleGridArray_apply (Real.sqrt (2 * T)) (path.state 0)
    (fun j ↦ t a (j + 1)-t a j)
    (fun j ↦ Call33.mixedStoppedHeight path K u R H (t a j) (t a j).coe_nonneg)
    (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (t a) w i (hspec a).1
  have hlim := corrected_right_endpoint_tendsto_on_path path K hT u R H.coe_nonneg w hc hw.1
    s.property (n := n) (m := m) (t := t) (fun a ↦ (uniformStopGrid_strictMono hH a).monotone)
    (uniformStopGrid_zero H) (fun a ↦ by simp [t, n]) (fun a ↦ (hspec a).1)
    (fun a ↦ (hspec a).2.2.1) (fun a ↦ (hspec a).2.2.2) (uniformStopMesh_nonneg H)
    (fun a j _ ↦ le_of_eq (uniformStopGrid_step H a j)) (uniformStopMesh_tendsto H) i (hw0 i)
  apply hlim.congr' (Eventually.of_forall fun a ↦ ?_)
  rw [mixed_array_gridArray, heq a]
  rfl

private theorem mixed_corrected_input_aemeasurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R : ℝ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H) :
    AEMeasurable (mixedCorrectedInput path K u R H) P := by
  let : Nonempty (Horizon H) := ⟨⟨0, le_rfl, H.coe_nonneg⟩⟩
  let U (w : Ω) := (mixedCorrectedInput path K u R H w).2
  have hEval (s : Horizon H) : AEMeasurable (fun w ↦ U w s) P := by
    apply aemeasurable_of_tendsto_metrizable_ae' _
      (native_mixed_sample_ae_tendsto path K hT u R hH s)
    intro a
    have he : Measurable (sampleGridArray (ι := ι) (Real.sqrt (2 * T)) (uniformStopGrid H a)
        (a + 1) s) := by
      unfold sampleGridArray
      apply Measurable.const_smul _ (Real.sqrt (2 * T))
      apply Finset.measurable_fun_sum
      intro j _
      split
      · exact measurable_pi_apply j.succ
      · exact measurable_const
    exact he.comp_aemeasurable (native_input_array_aemeasurable path K u R H _ _)
  let f (w : Ω) (i : ι) : C(Horizon H, ℝ) :=
    (⟨fun x : ι → ℝ ↦ x i, continuous_apply i⟩ : C(ι → ℝ, ℝ)).comp (U w)
  have hf (i : ι) : AEMeasurable (fun w ↦ f w i) P := by
    apply aemeasurable_continuousPath
    intro t
    exact (measurable_pi_apply i).comp_aemeasurable (hEval t)
  have hp : Measurable (ContinuousMap.pi : (ι → C(Horizon H, ℝ)) → StatePath ι H) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hEq : (fun w ↦ ContinuousMap.pi (f w)) = U := by
    funext w
    apply ContinuousMap.ext
    intro t
    rfl
  have hU : AEMeasurable U P := by
    rw [← hEq]
    exact hp.comp_aemeasurable (AEMeasurable.of_eval hf)
  exact (path.state_measurable 0 le_rfl).aemeasurable.prodMk hU

/-- Under the normalized fixed-radius mixed tilt, the actual corrected
continuous input has the same joint law as the physical target's initial
state and additive Brownian forcing. The target may have different
quadratic stiffness; locality and radius removal are subsequent steps. -/
theorem native_mixed_stopped_input_hasLaw [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ a k u R : ℝ}
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) (fun _ ↦ u) 0 T)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hR : 0 < R) (hT : 0 < T)
    (hnear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k) < α / 4)
    {H : ℝ≥0} (hH : 0 < H) :
    let K := harmonicGraphMatrix G a k
    HasLaw (mixedCorrectedInput path K u R H)
      (P'.map (target.horizonInput H))
      (P.withDensity (fun w ↦ ENNReal.ofReal (mixedStoppedWeight path K u R H w))) := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  let K := harmonicGraphMatrix G a k
  let t := uniformStopGrid H
  let n (m : ℕ) := m + 1
  let σ := Real.sqrt (2 * T)
  let q (m : ℕ) := mixedGridDensity path K u R H (t m) (n m)
  let r := mixedStoppedWeight path K u R H
  let Q := P.withDensity (fun w ↦ ENNReal.ofReal (r w))
  let U := mixedCorrectedInput path K u R H
  let U' := target.horizonInput H
  obtain ⟨hInit, hStart, _, _, _⟩ := native_graph_initial_facts G path hα hκ hT hu hnear
  have hq (m : ℕ) := mixed_grid_finite_measurable path K u R H (t m) (n m)
  obtain ⟨hr, hfi, hL1, _, hmass⟩ := native_mixed_L1_and_mass G path hα hκ hT hu hnear hR hH'
    (n := n) (t := t) (fun m ↦ uniformStopGrid_strictMono hH m)
    (uniformStopGrid_zero H) (fun m ↦ by simp [n, t]) (uniformStopMesh_nonneg H)
    (fun m j _ ↦ le_of_eq (uniformStopGrid_step H m j)) (uniformStopMesh_tendsto H)
  let : IsProbabilityMeasure Q := ⟨hmass⟩
  have hU : AEMeasurable U P := mixed_corrected_input_aemeasurable path K u R hT hH
  have hUQ : AEMeasurable U Q := hU.mono_ac (withDensity_absolutelyContinuous _ _)
  have hU' : AEMeasurable U' P' :=
    target.initial.aemeasurable.prodMk (target.forcingSegment_aemeasurable hH')
  let : Nonempty (Horizon H) := ⟨⟨0, le_rfl, H.coe_nonneg⟩⟩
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
  let A (m : ℕ) := nativeInputArray path K u R H (t m) (n m)
  let A' (m : ℕ) := targetRawInputArray target (t m) (n m)
  let e (m : ℕ) := sampleGridCode (ι := ι) d J σ (t m) (n m)
  let F (m : ℕ) (w : Ω) := φ (e m (A m w))
  let F' (m : ℕ) (w : Ω') := φ (e m (A' m w))
  let G₁ (w : Ω) := φ (enc (U w))
  let G₂ (w : Ω') := φ (enc (U' w))
  have hA (m : ℕ) := native_input_array_aemeasurable path K u R H (t m) (n m)
  have hRaw (m : ℕ) := native_target_raw_input_law K u target hT (uniformStopGrid_strictMono hH m)
    (uniformStopGrid_zero H m) (n m)
  have hMix (m : ℕ) := native_mixed_input_array_law path K hT u R H
    (uniformStopGrid_strictMono hH m) (uniformStopGrid_zero H m) (n m) hStart hInit
  have hA' (m : ℕ) : AEMeasurable (A' m) P' := (hRaw m).aemeasurable
  have he (m : ℕ) : Measurable (e m) := measurable_sampleGridCode d J σ (t m) (n m)
  have hF (m : ℕ) : AEStronglyMeasurable (F m) P :=
    (φ.continuous.measurable.comp_aemeasurable ((he m).comp_aemeasurable (hA
      m))).aestronglyMeasurable
  have hF' (m : ℕ) : AEStronglyMeasurable (F' m) P' :=
    (φ.continuous.measurable.comp_aemeasurable ((he m).comp_aemeasurable (hA'
      m))).aestronglyMeasurable
  have hcode : ∀ᵐ w ∂P, Tendsto (fun m ↦ e m (A m w)) atTop (𝓝 (enc (U w))) := by
    have hall := ae_all_iff.mpr fun j : ℕ ↦ native_mixed_sample_ae_tendsto path K hT u R hH (d j)
    filter_upwards [hall] with w hw
    rw [tendsto_pi_nhds]
    rintro ⟨j, hj⟩
    cases j with
    | none => simpa only [e, A, sampleGridCode, nativeInputArray, Fin.cases_zero, enc,
        Finset.restrict, Call22.denseInputCode, U, mixedCorrectedInput] using
          (tendsto_const_nhds (x := path.state 0 w) : Tendsto _ atTop _)
    | some j =>
      simpa only [e, A, sampleGridCode, enc, Finset.restrict, Call22.denseInputCode, σ, t, n, U]
        using hw j
  have hconv : ∀ᵐ w ∂P, Tendsto (fun m ↦ F m w) atTop (𝓝 (G₁ w)) :=
    hcode.mono (fun _ h ↦ (φ.continuous.tendsto _).comp h)
  have hconv' : ∀ᵐ w ∂P', Tendsto (fun m ↦ F' m w) atTop (𝓝 (G₂ w)) :=
    (native_target_gridCode_ae_tendsto target hH d J).mono fun w h ↦ by
      have h' : Tendsto (fun m ↦ e m (A' m w)) atTop (𝓝 (enc (U' w))) := by
        apply h.congr' (Eventually.of_forall fun m ↦ ?_)
        exact (congrArg (e m) (target_array_gridArray K u target (t m) (n m) w)).symm
      exact (φ.continuous.tendsto _).comp h'
  have hpos : ∀ᵐ w ∂P, 0 ≤ r w := Eventually.of_forall fun _ ↦ by
    have hn (g : ι → ℝ) (K' : ι → ι → ℝ) : 0 ≤ gibbsNormalizer g 0 K' T :=
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    exact mul_nonneg (div_nonneg (hn _ _) (hn _ _)) (Real.exp_nonneg _)
  have hRef := Call21.bounded_withDensity_transfer (fun m ↦ (hq m).2)
    (fun m ↦ Eventually.of_forall (hq m).1) hfi (memLp_one_iff_integrable.mp
      (hr.mono_exponent (by norm_num)))
    hpos hL1 hF (fun m ↦ Eventually.of_forall fun w ↦ φ.norm_coe_le_norm _) hconv
  have hTar := tendsto_integral_of_dominated_convergence (μ := P') (fun _ ↦ ‖φ‖)
    hF' (integrable_const _) (fun m ↦ Eventually.of_forall fun w ↦ φ.norm_coe_le_norm _) hconv'
  have hsame (m : ℕ) : (∫ w, F m w ∂(P.withDensity (q m))) = ∫ w, F' m w ∂P' := by
    have hm : (P.withDensity (q m)).map (A m) = P'.map (A' m) :=
      (hMix m).map_eq.trans (hRaw m).map_eq.symm
    have hv : Measurable (fun z ↦ φ (e m z)) := φ.continuous.measurable.comp (he m)
    calc
      _ = ∫ z, φ (e m z) ∂((P.withDensity (q m)).map (A m)) :=
        (integral_map (hMix m).aemeasurable hv.aestronglyMeasurable).symm
      _ = ∫ z, φ (e m z) ∂(P'.map (A' m)) := by rw [hm]
      _ = _ := integral_map (hA' m) hv.aestronglyMeasurable
  have hRef0 : Tendsto (fun m ↦ ∫ w, F m w ∂(P.withDensity (q m))) atTop (𝓝 (∫ w, G₁ w ∂Q)) :=
    hRef
  have hRef' : Tendsto (fun m ↦ ∫ w, F' m w ∂P') atTop (𝓝 (∫ w, G₁ w ∂Q)) :=
    hRef0.congr' (Eventually.of_forall hsame)
  exact tendsto_nhds_unique hRef' hTar

end C173.Call46
