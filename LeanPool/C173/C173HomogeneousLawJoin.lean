/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173ContinuumPath
public import LeanPool.C173.C173ContinuumInputUnstop
public import LeanPool.C173.C173Call16GraphPushforward

/-! # C173 Homogeneous Law Join -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace C173

open Pathwise

noncomputable section

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {K : ι → ι → ℝ} {T : ℝ}

/-- Under the corrected input over the full window, the reference state
satisfies the literal nonlinear shifted integral equation. -/
theorem correctedInput_full_graph_ae (path : GibbsQuarticPath P K 0 0 T)
    (u : ℝ) {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂P, let input := correctedInput path u hH.le H w
      (input, path.stateSegment H w - input.2) ∈ shiftedSolutionGraph hH.le K (fun _ ↦ u) 0 := by
  have hzero : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (path.brownian i).eval_zero_ae_eq_zero
  filter_upwards [path.horizonInput_shiftedSegment_mem_graph hH, hzero] with w hgraph hz
  let X := path.stateSegment H w
  let B := path.forcingSegment H w
  let Y := path.shiftedSegment H w
  let Z := (correctedInput path u hH.le H w).2
  have hzero' : path.state 0 w = path.shifted w 0 := by
    funext i
    simp only [GibbsQuarticPath.state, Pi.add_apply, additiveNoise, Real.toNNReal_zero, hz,
      mul_zero, add_zero]
  have hXY (s : ℝ) : extendPath hH.le X s = extendPath hH.le Y s + extendPath hH.le B s := rfl
  have hXZ (s : ℝ) : extendPath hH.le (X - Z) s + extendPath hH.le Z s = extendPath hH.le X s := by
    simp only [extendPath, ContinuousMap.sub_apply, sub_add_cancel]
  change ((path.state 0 w, Z), X-Z) ∈ shiftedSolutionGraph hH.le K (fun _ ↦ u) 0
  intro t i
  change (X-Z) t i = path.state 0 w i + ∫ s in 0..(t : ℝ),
    drift K (fun _ ↦ u) 0 (extendPath hH.le (X-Z) s + extendPath hH.le Z s) i
  simp only [hXZ, hzero']
  have hY := hgraph t i
  change Y t i = path.shifted w 0 i + ∫ s in 0..(t : ℝ),
    drift K 0 0 (extendPath hH.le Y s + extendPath hH.le B s) i at hY
  simp only [← hXY] at hY
  have hZ :
      Z t i = B t i + u * (∫ s in 0..(t : ℝ), (extendPath hH.le X s i) ^ 3) := by
    simp only [Z, correctedInput, cubicCorrection, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, min_eq_left t.property.2, B, X]
  have hdiff (s : ℝ) :
      drift K (fun _ ↦ u) 0 (extendPath hH.le X s) i =
        drift K 0 0 (extendPath hH.le X s) i - u * (extendPath hH.le X s i) ^ 3 := by
    simp only [Pathwise.drift, Pi.zero_apply, zero_mul, sub_zero]
  have hBase : Continuous (fun s ↦ drift K 0 0 (extendPath hH.le X s) i) := by
    have hD : Continuous (fun x : ι → ℝ ↦ drift K 0 0 x i) := by unfold Pathwise.drift; fun_prop
    exact hD.comp (X.continuous.comp continuous_projIcc)
  have hCube : Continuous (fun s ↦ (extendPath hH.le X s i) ^ 3) :=
    ((continuous_apply i).comp (X.continuous.comp continuous_projIcc)).pow 3
  simp only [ContinuousMap.sub_apply, Pi.sub_apply, hZ]
  change Y t i + B t i - (B t i + u * (∫ s in 0..(t : ℝ), (extendPath hH.le X s i) ^ 3)) = _
  simp_rw [hdiff]
  rw [intervalIntegral.integral_sub (hBase.intervalIntegrable _ _)
    ((hCube.intervalIntegrable _ _).const_mul u),
    intervalIntegral.integral_const_mul, hY]
  ring

/-- Once the exact stopped corrected-input laws have been identified, the
uniform envelope, native integral graph and path-density pullback yield
the unstopped homogeneous path law. -/
theorem homogeneous_full_likelihood_of_stopped_input [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T)
    {adj : ι → ι → ℝ} (hsym : ∀ i j, adj i j = adj j i) (hpos : ∀ i j, 0 ≤ adj i j)
    {α κ u : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hT : 0 < T)
    (hK : ∀ x i, quarticForce K 0 0 x i = α * x i + κ * RootDensity.spring adj x i)
    (target : GibbsQuarticPath P' K (fun _ ↦ u) 0 T)
    {H : ℝ≥0} (hH : 0 < H)
    (hstopped : ∀ R : ℕ, HasLaw
      (fun w ↦ correctedInput path u (NNReal.coe_nonneg H) (radiusStop path (R + 1 : ℕ) H w) w)
      (P'.map (target.horizonInput H))
      (P.withDensity (fun w ↦ ENNReal.ofReal (nativeStoppedWeight path u (R + 1 : ℕ) H w)))) :
    P'.map (target.stateSegment H) =
      (P.map (path.stateSegment H)).withDensity (fun p ↦
        ENNReal.ofReal (statePathWeight (NNReal.coe_nonneg H) K T u p)) := by
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  let U := correctedInput path u (NNReal.coe_nonneg H)
  let Q := P.withDensity (fun w ↦ ENNReal.ofReal (nativeWeightUntil path u H w))
  have hR (R : ℕ) : 0 ≤ ((R + 1 : ℕ) : ℝ) := by positivity
  have hU := native_inputLaw_of_stopped path hsym hpos hα hκ hu hT hK hH' U
    (fun R ↦ nativeStoppedWeight_aemeasurable path hT u _ (hR R) hH)
    (fun R ↦ correctedInput_aemeasurable path u hH' (radiusStop_aemeasurable path _ hH))
    (correctedInput_aemeasurable path u hH' aemeasurable_const) hstopped
  have hTarget : HasLaw (target.horizonInput H) (P'.map (target.horizonInput H)) P' :=
    ⟨target.initial.aemeasurable.prodMk (target.forcingSegment_aemeasurable hH'), rfl⟩
  let Y (w : Ω) := path.stateSegment H w - (U H w).2
  have hY : AEMeasurable Y Q := (path.stateSegment_aemeasurable hH' |>.mono_ac
    (withDensity_absolutelyContinuous _ _)).sub (measurable_snd.comp_aemeasurable hU.aemeasurable)
  have hYS : ∀ᵐ w ∂Q, (U H w, Y w) ∈ shiftedSolutionGraph (NNReal.coe_nonneg H) K (fun _ ↦ u) 0 :=
    (withDensity_absolutelyContinuous P _).ae_le (correctedInput_full_graph_ae path u hH')
  have hmap := Call16.stateLaw_eq_of_graph (NNReal.coe_nonneg H) K (fun _ ↦ u) 0
    (fun _ ↦ hu) hU hTarget hY (target.shiftedSegment_aemeasurable hH') hYS
    (target.horizonInput_shiftedSegment_mem_graph hH')
  have hSX : (fun w ↦ Y w + (U H w).2) = path.stateSegment H := by
    funext w
    exact sub_add_cancel _ _
  rw [hSX] at hmap
  change Q.map (path.stateSegment H) = P'.map (target.stateSegment H) at hmap
  have hQ : Q =
      P.withDensity ((fun p ↦ ENNReal.ofReal (statePathWeight (NNReal.coe_nonneg H) K T u
        p)) ∘ path.stateSegment H) := by
    apply withDensity_congr_ae
    exact (nativeWeightUntil_eq_statePathWeight_ae path u hH').mono
      (fun w hw ↦ congrArg ENNReal.ofReal hw)
  change P'.map (target.stateSegment H) = _
  rw [← hmap, hQ]
  exact Call16.map_density_of_state (path.stateSegment_aemeasurable hH')
    (ENNReal.measurable_ofReal.comp (continuous_statePathWeight (NNReal.coe_nonneg H) K T
      u).measurable)

end
end C173
