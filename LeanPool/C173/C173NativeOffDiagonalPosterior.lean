/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeJointMixedClock
public import LeanPool.C173.C173ObservedStrongFirst
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Genuine mixed density and normalized scores on one fixed original observation kernel -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators Topology

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
private theorem measurable_state_interval {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H ↦ ∫ t in 0..H, f (extendPath hH p t)) := by
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hj : Continuous (fun z : StatePath ι H × ℝ ↦ f (extendPath hH z.1 z.2)) :=
    hf.comp (continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 H))
  simpa only [intervalIntegral.integral_of_le hH] using hm.measurable

private theorem measurable_linearScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ K D : ι → ι → ℝ) (T u du : ℝ) :
    Measurable (fun p : StatePath ι H ↦
      mixedActionLinearScore K₀ K D T u du H (extendPath hH p)) := by
  have hW : Continuous (quarticPotential (fun _ : ι ↦ du) 0 D) := by
    unfold quarticPotential
    fun_prop
  have he (t : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p t) :=
    continuous_eval_const (projIcc 0 H hH t)
  have hMass : Continuous (radiusSq : (ι → ℝ) → ℝ) := by unfold radiusSq; fun_prop
  have hProd : Continuous (fun x : ι → ℝ ↦ ∑ i, mixedDirectionalForce D du x i *
      (quarticForce K₀ 0 0 x i + extraForce K₀ K u x i)) := by
    unfold mixedDirectionalForce quarticForce extraForce Call33.deltaForce
    fun_prop
  exact (((((hW.comp (he 0)).measurable.add (hW.comp (he H)).measurable).neg.div_const
      (2 * T)).add measurable_const).add ((measurable_state_interval hH hMass).const_mul (3
        * du/2))).sub
      ((measurable_state_interval hH hProd).div_const (2 * T))

variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem measurable_nativeGraphPathMixedScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) (w : List NativeGraphParams) :
    Measurable (fun p : StatePath ι H ↦ nativeGraphPathMixedScore G hH p K₀ T w θ) := by
  have hS (v : NativeGraphParams) :
      Measurable (fun p : StatePath ι H ↦ nativeGraphActionSlope G hH p K₀ T θ v) :=
    measurable_linearScore hH K₀ (harmonicGraphMatrix G θ.1 θ.2.1)
      (harmonicGraphMatrix G v.1 v.2.1) T θ.2.2 v.2.2
  have hC (v w : NativeGraphParams) :
      Measurable (fun p : StatePath ι H ↦ nativeGraphActionCross G hH p T v w) := by
    have hf : Continuous (fun x : ι → ℝ ↦ ∑ i,
        mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1) v.2.2 x i *
        mixedDirectionalForce (harmonicGraphMatrix G w.1 w.2.1) w.2.2 x i) := by
      unfold mixedDirectionalForce
      fun_prop
    exact (measurable_state_interval hH hf).neg.div_const (2 * T)
  have hEval (e : NativeMixedScorePoly) : Measurable (fun p : StatePath ι H ↦
      e.eval (nativeGraphActionSlope G hH p K₀ T θ) (nativeGraphActionCross G hH p T)
        (fun j ↦ nativeGraphPartitionRatio G T j θ)) := by
    induction e with
    | coeff _ | ratio _ => exact measurable_const
    | slope v => exact hS v
    | cross v w => exact hC v w
    | neg _ he => exact he.neg
    | add _ _ he hf => exact he.add hf
    | mul _ _ he hf => exact he.mul hf
  exact hEval (NativeMixedScorePoly.score w)

private theorem measurable_nativeGraphPathDensity {H : ℝ} (hH : 0 ≤ H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (θ : NativeGraphParams) :
    Measurable (fun p : StatePath ι H ↦ nativeGraphPathDensity G hH p K₀ T θ) :=
  ((Real.continuous_exp.comp (continuous_mixedFullAction hH K₀
    (harmonicGraphMatrix G θ.1 θ.2.1) T θ.2.2)).const_mul
    (gibbsNormalizer 0 0 K₀ T/gibbsNormalizer (fun _ ↦ θ.2.2) 0
      (harmonicGraphMatrix G θ.1 θ.2.1) T)).measurable

/-- The actual mixed observed density jet, using the same fixed kernel
of the native unweighted physical readout as for the unrestricted law. -/
def nativeGraphConditionalMixedJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  ∫ p, nativeGraphPathDensity G hH p K₀ T θ *
    nativeGraphPathMixedScore G hH p K₀ T w θ ∂condDistrib id obs μ y

/-- The actual posterior mixed density jet is measurable in the observed
readout, for every fixed chart point and word. -/
theorem measurable_nativeGraphConditionalMixedJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) :
    Measurable (nativeGraphConditionalMixedJet G hH μ K₀ T w θ) := by
  unfold nativeGraphConditionalMixedJet
  exact (((measurable_nativeGraphPathDensity G hH K₀ T θ).mul
    (measurable_nativeGraphPathMixedScore G hH K₀ T θ
      w)).stronglyMeasurable.integral_kernel).measurable

/-- The actual raw off-diagonal mixed density jets are jointly continuous
on the physical compact chart on one common conull set, and true
differentiation on any physical affine segment inserts the new word
direction. The common set works for all words and continuum directions,
not just countably many parameter values. -/
theorem nativeGraphConditionalMixedJet_joint [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let r := nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T
    ∀ᵐ y ∂μ.map obs,
      (∀ θ ∈ s, 0 < r [] θ y) ∧
      (∀ w, ContinuousOn (fun θ ↦ r w θ y) s) ∧
      ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
        (∀ t ∈ q, a + t • v ∈ s) → ∀ t ∈ q,
        HasDerivWithinAt (fun z : ℝ ↦ r w (a + z • v) y) (r (v::w) (a + t • v) y) q t := by
  classical
  let K₀ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let η := condDistrib id obs μ
  let R (θ : NativeGraphParams) (p : StatePath ι H) := nativeGraphPathDensity G H.coe_nonneg
    p K₀ T θ
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (p : StatePath ι H) :=
    R θ p * nativeGraphPathMixedScore G H.coe_nonneg p K₀ T w θ
  let r := nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T
  let b := (ρmax + 2 * absEntries K₀ * ρmax + ρmax ^ 2)/(4 * T)
  let W (p : StatePath ι H) := 1 + physicalEnergyPower H 3 p
  obtain ⟨c, _, hClock⟩ := nativeGraphPathDensity_joint_clock_envelope G hα hκ hT hmin hU hρmax
    hH hsk hsn hBox hNear hMoment path hind
  let E (n : ℕ) (p : StatePath ι H) := c * (Real.exp (b * physicalEnergyPower H 1 p) * (W p) ^ n)
  have hEm (n : ℕ) : Measurable (E n) := (hClock n).1
  have hEi (n : ℕ) : Integrable (E n) μ := (hClock n).2.1
  have hBox' (θ : NativeGraphParams) (hθ : θ ∈ s) :
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 := ⟨(hBox θ hθ).1, (hBox θ hθ).2.1, (hBox θ hθ).2.2.1⟩
  have hG (w : List NativeGraphParams) :=
    nativeGraphPathMixedScore_compact_growth G K₀ hT hmin H w hsk hsn hBox'
  choose C hC hGrowth using hG
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have hobs : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hCond : ∀ᵐ y ∂μ.map obs, ∀ k : ℕ, Integrable (E k) (η y) := by
    rw [ae_all_iff]
    intro k
    have hp : Integrable (fun z : C(Horizon H, ℝ) × StatePath ι H ↦ E k z.2)
        (μ.map (fun p ↦ (obs p, id p))) :=
      (integrable_map_measure ((hEm k).comp measurable_snd).aestronglyMeasurable
        (hobs.prodMk measurable_id).aemeasurable).2 (hEi k)
    exact ((hp.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      hobs.aemeasurable aemeasurable_id).2 hp).1
  have hJm (w : List NativeGraphParams) (θ : NativeGraphParams) : Measurable (J w θ) :=
    (measurable_nativeGraphPathDensity G H.coe_nonneg K₀ T θ).mul
      (measurable_nativeGraphPathMixedScore G H.coe_nonneg K₀ T θ w)
  have hPos (θ : NativeGraphParams) (hθ : θ ∈ s) (p : StatePath ι H) : 0 < R θ p :=
    ((hClock 0).2.2 θ hθ p).1
  have hJb (w : List NativeGraphParams) (θ : NativeGraphParams) (hθ : θ ∈ s) (p : StatePath ι H) :
      ‖J w θ p‖ ≤ C w * E w.length p := by
    unfold J
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hPos θ hθ p)]
    calc
      _ ≤ R θ p * (C w * (W p) ^ w.length) := mul_le_mul_of_nonneg_left (hGrowth w θ hθ p)
        (hPos θ hθ p).le
      _ = C w * (R θ p * (W p) ^ w.length) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hClock w.length).2.2 θ hθ p).2 (hC w)
  filter_upwards [hCond] with y hy
  have hJi (w : List NativeGraphParams) (θ : NativeGraphParams) (hθ : θ ∈ s) : Integrable (J
    w θ) (η y) :=
    ((hy w.length).const_mul (C w)).mono' (hJm w θ).aestronglyMeasurable
      (Eventually.of_forall (hJb w θ hθ))
  change (∀ θ ∈ s, 0 < r [] θ y) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    have hFzero : J [] θ = R θ := by funext p; exact mul_one _
    have hi : Integrable (R θ) (η y) := hFzero ▸ hJi [] θ hθ
    have hS : Function.support (R θ) = univ := by
      ext p
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hPos θ hθ p).ne'
    change 0 < ∫ p, J [] θ p ∂η y
    rw [hFzero, integral_pos_iff_support_of_nonneg (fun p ↦ (hPos θ hθ p).le) hi, hS]
    simp
  · intro w θ hθ
    change Tendsto (fun θ ↦ ∫ p, J w θ p ∂η y) (𝓝[s] θ) (𝓝 (∫ p, J w θ p ∂η y))
    refine tendsto_integral_filter_of_dominated_convergence (μ := η y) (F := J w)
      (fun p ↦ C w * E w.length p) ?_ ?_ ((hy w.length).const_mul _) ?_
    · exact Eventually.of_forall (fun z ↦ (hJm w z).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Eventually.of_forall (hJb w z hz)
    · exact Eventually.of_forall (fun p ↦
        nativeGraphPathMixedDensityJet_continuousOn G H.coe_nonneg p K₀ hT hmin w hBox' θ hθ)
  · intro w a v q hq hLine t ht
    change HasDerivWithinAt (fun z ↦ ∫ p, J w (a + z • v) p ∂η y)
      (∫ p, J (v::w) (a + t • v) p ∂η y) q t
    refine hasDerivWithinAt_integral_on_segment_of_derivative_bound
      (D := fun z ↦ J (v::w) (a + z • v)) hq ht
      (fun z hz ↦ hJi w _ (hLine z hz)) ((hy (v::w).length).const_mul (C (v::w))) ?_
    exact Eventually.of_forall (fun p z hz ↦
      ⟨nativeGraphPathMixedDensityJet_segment_deriv G H.coe_nonneg p K₀ hT hmin hq a v w hz
        (fun u hu ↦ hBox' _ (hLine u hu)), hJb (v::w) _ (hLine z hz) p⟩)

end C173.Call47
