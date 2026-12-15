/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173SolutionGraph
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.Sequences

/-! # Dense joint cylinders determine the native C173 graph input law

The distinguished coordinate none represents the initial state. The other
coordinates are evaluations of the forcing path on a fixed dense sequence.
-/

@[expose] public section
noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace C173.Call22
open C173.Pathwise

variable {ι : Type*} [Fintype ι] {H : ℝ}

/-- Exact common input space consumed by the native solution graph. -/
abbrev GraphInput (ι : Type*) (H : ℝ) := (ι → ℝ) × StatePath ι H

/-- Encode the start at none and forcing evaluations at dense labels some j. -/
def denseInputCode (d : ℕ → Horizon H) (x : GraphInput ι H) : Option ℕ → ι → ℝ
  | none => x.1
  | some j => x.2 (d j)

omit [Fintype ι] in
/-- The dense code is measurable for the actual continuous-path Borel law. -/
theorem measurable_denseInputCode [Finite ι] (d : ℕ → Horizon H) :
    Measurable (denseInputCode (ι := ι) d) := by
  let : Fintype ι := Fintype.ofFinite ι
  apply Measurable.of_eval
  intro j
  cases j with
  | none => exact measurable_fst
  | some j => exact (ContinuousMap.measurable_eval (d j)).comp measurable_snd

omit [Fintype ι] in
/-- The dense evaluations together with the start generate the graph input
sigma-algebra, not merely a product cylinder quotient. -/
theorem denseInputCode_comap [Finite ι] (d : ℕ → Horizon H) (hd : DenseRange d) :
    (inferInstance : MeasurableSpace (Option ℕ → ι → ℝ)).comap
      (denseInputCode (ι := ι) d) =
    (inferInstance : MeasurableSpace (GraphInput ι H)) := by
  let : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm (measurable_denseInputCode d).comap_le
  let m : MeasurableSpace (GraphInput ι H) :=
    (inferInstance : MeasurableSpace (Option ℕ → ι → ℝ)).comap (denseInputCode d)
  have hcode : Measurable[m] (denseInputCode (ι := ι) d) :=
    comap_measurable (denseInputCode d)
  have hstart : Measurable[m] (Prod.fst : GraphInput ι H → (ι → ℝ)) :=
    (measurable_pi_apply none).comp hcode
  have hpath : Measurable[m] (Prod.snd : GraphInput ι H → StatePath ι H) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    have hs : s ∈ closure (range d) := by rw [hd.closure_range]; exact mem_univ s
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hs
    refine measurable_of_tendsto_metrizable
      (f := fun n (x : GraphInput ι H) => x.2 (u n)) (fun n => ?_) ?_
    · obtain ⟨j, hj⟩ := hu n
      rw [← hj]
      exact (measurable_pi_apply (some j)).comp hcode
    · rw [tendsto_pi_nhds]
      intro x
      exact ((x.2).continuous.tendsto s).comp hut
  have hid : @Measurable (GraphInput ι H) ((ι → ℝ) × StatePath ι H)
      m Prod.instMeasurableSpace id := hstart.prodMk hpath
  change Prod.instMeasurableSpace ≤ m
  simpa only [MeasurableSpace.comap_id] using hid.comap_le

omit [Fintype ι] in
/-- Dense-code pushforward is injective on measures on the native graph input space. -/
theorem denseInputCode_map_injective [Finite ι] (d : ℕ → Horizon H) (hd : DenseRange d) :
    Injective (Measure.map (denseInputCode (ι := ι) d)) := by
  let : Fintype ι := Fintype.ofFinite ι
  intro M N h
  ext1 s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (Option ℕ → ι → ℝ)).comap
      (denseInputCode (ι := ι) d)] s := by
    rwa [denseInputCode_comap d hd]
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  have he := congrArg (fun q : Measure (Option ℕ → ι → ℝ) => q t) h
  simpa only [Measure.map_apply (measurable_denseInputCode d) ht] using he

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] in
/-- Joint start/forcing law from finite cylinders on the dense time family.
The input may already contain the physical scale sqrt(2T). -/
theorem graphInput_hasLaw_of_dense_cylinders [Finite ι]
    (d : ℕ → Horizon H) (hd : DenseRange d)
    {μ : Measure Ω} {input : Ω → GraphInput ι H} {target : Measure (GraphInput ι H)}
    [IsFiniteMeasure target] (hin : AEMeasurable input μ)
    (hfin : ∀ J : Finset (Option ℕ),
      μ.map (fun ω => J.restrict (denseInputCode d (input ω))) =
        target.map (fun x => J.restrict (denseInputCode d x))) :
    HasLaw input target μ := by
  let : Fintype ι := Fintype.ofFinite ι
  let P (J : Finset (Option ℕ)) : Measure (J → ι → ℝ) :=
    target.map (fun x => J.restrict (denseInputCode d x))
  let : ∀ J, IsFiniteMeasure (P J) := fun J =>
    target.isFiniteMeasure_map (fun x => J.restrict (denseInputCode d x))
  have hc := measurable_denseInputCode (ι := ι) d
  have hleft : IsProjectiveLimit ((μ.map input).map (denseInputCode d)) P := by
    intro J
    rw [AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hin,
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable
        (hc.comp_aemeasurable hin)]
    exact hfin J
  have hright : IsProjectiveLimit (target.map (denseInputCode d)) P := by
    intro J
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable
      hc.aemeasurable]
    rfl
  exact ⟨hin, denseInputCode_map_injective d hd (hleft.unique hright)⟩

end C173.Call22
