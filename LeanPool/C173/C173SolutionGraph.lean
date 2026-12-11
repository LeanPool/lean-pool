/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PathUniqueness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Order.ProjIcc

/-! The solution graph transfers input law to output law for the shifted integral equation. -/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace C173.Pathwise

noncomputable section

/-- Lusin–Souslin gives equality of measures carried by a common Borel set when
a continuous projection is injective there and the projection laws agree. -/
theorem measure_eq_of_supported_injective_projection
    {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    {s : Set A} (hs : MeasurableSet s) {f : A → B} (hf : Continuous f) (hinj : InjOn f s)
    {μ ν : Measure A} (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hmap : μ.map f = ν.map f) : μ = ν := by
  ext t ht
  let u := f '' (t ∩ s)
  have hu : MeasurableSet u :=
    (ht.inter hs).image_of_continuousOn_injOn hf.continuousOn (hinj.mono inter_subset_right)
  have hiff (x : A) (hx : x ∈ s) : x ∈ t ↔ x ∈ f ⁻¹' u := by
    constructor
    · intro hxt
      exact ⟨x, ⟨hxt, hx⟩, rfl⟩
    · rintro ⟨y, ⟨hyt, hys⟩, hy⟩
      exact hinj hys hx hy ▸ hyt
  calc
    μ t = μ (f ⁻¹' u) := measure_congr (hμ.mono hiff)
    _ = μ.map f u := (Measure.map_apply hf.measurable hu).symm
    _ = ν.map f u := by rw [hmap]
    _ = ν (f ⁻¹' u) := Measure.map_apply hf.measurable hu
    _ = ν t := (measure_congr (hν.mono hiff)).symm

variable {ι : Type*} [Fintype ι]

/-- A fixed interval of times, including both endpoints. -/
abbrev Horizon (H : ℝ) := ↥(Icc (0 : ℝ) H)

/-- A continuous state or forcing path on the observation interval. -/
abbrev StatePath (ι : Type*) (H : ℝ) := C(Horizon H, ι → ℝ)

/-- Initial vector and additive forcing are the input; the shifted path is the output. -/
abbrev SolutionTriple (ι : Type*) (H : ℝ) :=
  ((ι → ℝ) × StatePath ι H) × StatePath ι H

/-- Extend a continuous path constantly outside its time interval. -/
def extendPath {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H) (t : ℝ) : ι → ℝ :=
  p (projIcc 0 H hH t)

private theorem continuous_drift_coordinate (K : ι → ι → ℝ) (g h : ι → ℝ) (i : ι) :
    Continuous fun x ↦ drift K g h x i := by
  unfold drift
  fun_prop

private def driftMap (K : ι → ι → ℝ) (g h : ι → ℝ) (i : ι) : C(ι → ℝ, ℝ) :=
  ⟨fun x ↦ drift K g h x i, continuous_drift_coordinate K g h i⟩

private def integralPath {H : ℝ} (hH : 0 ≤ H) (t : Horizon H) :
    C(Horizon H, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s in 0..(t : ℝ), f (projIcc 0 H hH s)
      map_add' := by
        intro f g
        change (∫ s in 0..(t : ℝ), f (projIcc 0 H hH s) + g (projIcc 0 H hH s)) = _
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        change (∫ s in 0..(t : ℝ), r • f (projIcc 0 H hH s)) =
          r • ∫ s in 0..(t : ℝ), f (projIcc 0 H hH s)
        exact intervalIntegral.integral_smul _ _ }
    |(t : ℝ) - 0|
    (fun f ↦ by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ ↦ f.norm_coe_le_norm (projIcc 0 H hH s)))

omit [Fintype ι] in
/-- Integrating a continuous function of the extended state over the horizon is continuous
in the state path. -/
theorem continuous_extendPath_integral {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun p : StatePath ι H ↦ ∫ t in 0..H, f (extendPath hH p t)) :=
  (integralPath hH ⟨H, hH, le_rfl⟩).continuous.comp
    (ContinuousMap.continuous_postcomp (⟨f, hf⟩ : C(ι → ℝ, ℝ)))

omit [Fintype ι] in
/-- Integrating a continuous function of the extended state is measurable in the state path. -/
theorem measurable_extendPath_integral {H : ℝ} (hH : 0 ≤ H)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H ↦ ∫ t in 0..H, f (extendPath hH p t)) :=
  (continuous_extendPath_integral hH hf).measurable

/-- Exact graph of the printed shifted integral equation on the fixed interval.
The clamped path extensions only supply values under the usual real integral. -/
def shiftedSolutionGraph {H : ℝ} (hH : 0 ≤ H) (K : ι → ι → ℝ) (g h : ι → ℝ) :
    Set (SolutionTriple ι H) :=
  {q | ∀ (t : Horizon H) (i : ι), q.2 t i =
    q.1.1 i + ∫ s in 0..(t : ℝ), drift K g h (extendPath hH q.2 s + extendPath hH q.1.2 s) i}

/-- The graph is closed in the product of the continuous input and output path spaces. -/
theorem shiftedSolutionGraph_closed {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) : IsClosed (shiftedSolutionGraph hH K g h) := by
  have hc (t : Horizon H) (i : ι) :
      IsClosed {q : SolutionTriple ι H | q.2 t i =
        q.1.1 i + integralPath hH t ((driftMap K g h i).comp (q.2 + q.1.2))} := by
    apply isClosed_eq
    · exact (continuous_apply i).comp ((continuous_eval_const t).comp continuous_snd)
    · apply Continuous.add
      · exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
      · exact (integralPath hH t).continuous.comp
          ((ContinuousMap.continuous_postcomp (driftMap K g h i)).comp
            (continuous_snd.add (continuous_snd.comp continuous_fst)))
  convert isClosed_iInter (fun t : Horizon H ↦ isClosed_iInter (hc t)) using 1
  ext q
  simp only [shiftedSolutionGraph, mem_ofPred_eq, mem_iInter]
  rfl

private theorem shiftedSolutions_eq {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (x : ι → ℝ) (z y v : StatePath ι H)
    (hy : ((x, z), y) ∈ shiftedSolutionGraph hH K g h)
    (hv : ((x, z), v) ∈ shiftedSolutionGraph hH K g h) : y = v := by
  let primitive (p : StatePath ι H) (t : ℝ) (i : ι) :=
    x i + ∫ s in 0..t, drift K g h (extendPath hH p s + extendPath hH z s) i
  have hprimitive (p : StatePath ι H) (hp : ((x, z), p) ∈ shiftedSolutionGraph hH K g h)
      {t : ℝ} (ht : t ∈ Icc 0 H) : primitive p t = extendPath hH p t := by
    funext i
    rw [extendPath, projIcc_of_mem hH ht]
    exact (hp ⟨t, ht⟩ i).symm
  have hderiv (p : StatePath ι H) (hp : ((x, z), p) ∈ shiftedSolutionGraph hH K g h)
      (t : ℝ) (ht : t ∈ Icc 0 H) (i : ι) :
      HasDerivAt (fun s ↦ primitive p s i)
        (drift K g h (primitive p t + extendPath hH z t) i) t := by
    rw [hprimitive p hp ht]
    have hc : Continuous fun s ↦ drift K g h (extendPath hH p s + extendPath hH z s) i :=
      (continuous_drift_coordinate K g h i).comp
        ((p.continuous.comp continuous_projIcc).add (z.continuous.comp continuous_projIcc))
    exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x i)
  have hinit : primitive y 0 = primitive v 0 := by
    funext i
    simp [primitive]
  have heq := shifted_ode_unique K g h hg (extendPath hH z)
    (primitive y) (primitive v) (a := 0) (b := H) hinit (hderiv y hy) (hderiv v hv)
  apply ContinuousMap.ext
  intro t
  have ht := heq t.property
  rwa [hprimitive y hy t.property, hprimitive v hv t.property, extendPath, extendPath,
    projIcc_of_mem hH t.property] at ht

/-- The initial vector and forcing path determine the unique shifted solution on the graph. -/
theorem shiftedSolutionGraph_injOn {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    InjOn (Prod.fst : SolutionTriple ι H → (ι → ℝ) × StatePath ι H)
      (shiftedSolutionGraph hH K g h) := by
  rintro ⟨⟨x, z⟩, y⟩ hy ⟨⟨x', z'⟩, v⟩ hv hEq
  change (x, z) = (x', z') at hEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact congrArg (fun p ↦ ((x, z), p)) (shiftedSolutions_eq hH K g h hg x z y v hy hv)

/-- The continuous unweighted sum of the state coordinates. -/
def unweightedReadout : C(ι → ℝ, ℝ) :=
  ⟨fun x ↦ ∑ i, x i, by fun_prop⟩

/-- Observe the unweighted sum of the physical state, equal to shifted state plus forcing. -/
def solutionReadout {H : ℝ} (q : SolutionTriple ι H) : C(Horizon H, ℝ) :=
  unweightedReadout.comp (q.2 + q.1.2)

private theorem continuous_solutionReadout {H : ℝ} :
    Continuous (solutionReadout : SolutionTriple ι H → C(Horizon H, ℝ)) :=
  (ContinuousMap.continuous_postcomp unweightedReadout).comp
    (continuous_snd.add (continuous_snd.comp continuous_fst))

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Two continuous solutions driven by the same joint input law have the same
unweighted scalar path law. Their triples need only satisfy the integral equation
almost surely. Pointwise measurability suffices for the two output paths. -/
theorem solutionReadout_law_eq {H : ℝ} (hH : 0 ≤ H)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {μ : Measure Ω} {ν : Measure Ω'}
    {input : Ω → (ι → ℝ) × StatePath ι H} {input' : Ω' → (ι → ℝ) × StatePath ι H}
    {y : Ω → StatePath ι H} {y' : Ω' → StatePath ι H}
    {inputLaw : Measure ((ι → ℝ) × StatePath ι H)}
    (hi : HasLaw input inputLaw μ) (hi' : HasLaw input' inputLaw ν)
    (hym : ∀ t, Measurable fun w ↦ y w t) (hym' : ∀ t, Measurable fun w ↦ y' w t)
    (hy : ∀ᵐ w ∂μ, (input w, y w) ∈ shiftedSolutionGraph hH K g h)
    (hy' : ∀ᵐ w ∂ν, (input' w, y' w) ∈ shiftedSolutionGraph hH K g h) :
    ∃ law : Measure C(Horizon H, ℝ),
      HasLaw (fun w ↦ solutionReadout (input w, y w)) law μ ∧
      HasLaw (fun w ↦ solutionReadout (input' w, y' w)) law ν := by
  let q : Ω → SolutionTriple ι H := fun w ↦ (input w, y w)
  let q' : Ω' → SolutionTriple ι H := fun w ↦ (input' w, y' w)
  have hm : AEMeasurable q μ := hi.aemeasurable.prodMk
    (ContinuousMap.measurable_iff_eval.2 hym).aemeasurable
  have hm' : AEMeasurable q' ν := hi'.aemeasurable.prodMk
    (ContinuousMap.measurable_iff_eval.2 hym').aemeasurable
  have hs := (shiftedSolutionGraph_closed hH K g h).measurableSet
  have hmap : (μ.map q).map Prod.fst = (ν.map q').map Prod.fst := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.aemeasurable : AEMeasurable _ (μ.map q)) hm,
      AEMeasurable.map_map_of_aemeasurable
        (measurable_fst.aemeasurable : AEMeasurable _ (ν.map q')) hm']
    exact hi.map_eq.trans hi'.map_eq.symm
  let : CompleteSpace (StatePath ι H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon H) (ι → ℝ)).completeSpace
  let : PolishSpace (StatePath ι H) := inferInstance
  have heq : μ.map q = ν.map q' :=
    measure_eq_of_supported_injective_projection hs continuous_fst
      (shiftedSolutionGraph_injOn hH K g h hg)
      ((ae_map_iff hm hs).2 hy) ((ae_map_iff hm' hs).2 hy') hmap
  have hread := (continuous_solutionReadout (ι := ι) (H := H)).measurable
  let law := (μ.map q).map solutionReadout
  refine ⟨law, ?_, ?_⟩
  · exact (hasLaw_map hread.aemeasurable).comp (hasLaw_map hm)
  · rw [show law = (ν.map q').map solutionReadout by rw [← heq]]
    exact (hasLaw_map hread.aemeasurable).comp (hasLaw_map hm')

end

end C173.Pathwise
