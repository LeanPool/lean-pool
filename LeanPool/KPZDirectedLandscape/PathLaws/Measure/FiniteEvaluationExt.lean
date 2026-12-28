/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Topology.Sequences
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.DenseEmbedding

/-! Evaluation criteria for continuous-path measurability and equality in law. -/

@[expose] public section

open MeasureTheory Filter

namespace PathLaws

/-- Finite evaluation laws on a dense set determine a finite continuous-path measure.
This is the evaluation uniqueness step used in `prop:polyexist`. -/
theorem eq_of_finset_eval_map_eq_on_dense
    {I S : Type*} [TopologicalSpace I] [LocallyCompactSpace I]
    [SecondCountableTopology I] [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (μ ν : Measure C(I, S)) [IsFiniteMeasure μ] (D : Set I)
    (hD : Dense D)
    (h : ∀ F : Finset ↥D, μ.map (fun f (u : F) => f u.val.val) =
      ν.map (fun f (u : F) => f u.val.val)) : μ = ν := by
  let e : C(I, S) → (D → S) := fun f u => f u.val
  have he : Measurable e := .of_eval fun u => ContinuousMap.measurable_eval u.val
  -- Recover every evaluation as a sequential limit of evaluations on D.
  have hcomap : (MeasurableSpace.pi : MeasurableSpace (D → S)).comap e =
      (inferInstance : MeasurableSpace C(I, S)) := by
    apply le_antisymm he.comap_le
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    apply measurable_iff_comap_le.mp
    let : MeasurableSpace C(I, S) := MeasurableSpace.comap e MeasurableSpace.pi
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.mp (hD x)
    apply measurable_of_tendsto_metrizable
      (f := fun n (f : C(I, S)) => f (u n))
    · intro n
      exact (measurable_pi_apply (⟨u n, huD n⟩ : D)).comp (comap_measurable e)
    · exact tendsto_pi_nhds.mpr fun f => f.continuous.continuousAt.tendsto.comp hu
  -- Projective uniqueness includes the empty marginal and hence the total mass.
  let P : (F : Finset D) → Measure (F → S) :=
    fun F => μ.map (fun f (u : F) => f u.val.val)
  have hμ : IsProjectiveLimit (μ.map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) he]
    rfl
  have hν : IsProjectiveLimit (ν.map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) he]
    exact (h F).symm
  have hmap := hμ.unique hν
  -- Pull equality back through the evaluation-generated sigma-algebra.
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] A :=
    hcomap.symm ▸ hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hmap]

/-- Finite evaluation laws determine the law of a continuous-path random element,
as in [BI-7.1] and [BI-7.2]. The empty family also determines the total mass. -/
theorem identDistrib_continuous_of_fin_eval
    {Ω Ω' I S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P]
    {U : Ω → C(I, S)} {V : Ω' → C(I, S)}
    (hU : AEMeasurable U P) (hV : AEMeasurable V Q)
    (hfin : ∀ (n : ℕ) (x : Fin n → I),
      ProbabilityTheory.IdentDistrib (fun ω i => U ω (x i)) (fun ω i => V ω (x i)) P Q) :
    ProbabilityTheory.IdentDistrib U V P Q := by
  classical
  refine ⟨hU, hV, ?_⟩
  apply eq_of_finset_eval_map_eq_on_dense _ _ Set.univ dense_univ
  intro F
  -- Reindex the finite marginal by Fin n, without discarding the empty case.
  let e := Fintype.equivFin F
  have hlaw := hfin (Fintype.card F) (fun i => (e.symm i).val.val)
  have hr := hlaw.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))
  have hm : Measurable (fun f : C(I, S) => fun u : F => f u.val.val) :=
    Measurable.of_eval fun u => ContinuousMap.measurable_eval u.val.val
  -- Transport evaluations through the two path laws, then use measure uniqueness.
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hU,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hV]
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hr.map_eq

/-- A.e. measurability at countably many dense times gives path a.e. measurability,
as used for Brownian paths in [BI-2.1]. The underlying measure need not be complete. -/
theorem aemeasurable_continuousMap_of_eval_on_dense
    {Ω I S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {U : Ω → C(I, S)}
    (D : Set I) [Countable D] (hD : Dense D)
    (hU : ∀ x : D, AEMeasurable (fun ω => U ω x.val) P) : AEMeasurable U P := by
  let m := TopologicalSpace.upgradeIsCompletelyMetrizable S
  let : MetricSpace S := m.toMetricSpace
  let : CompleteSpace S := m.toCompleteSpace
  let e : C(I, S) → D → S := fun f x => f x.val
  -- Dense evaluations separate continuous paths and give a measurable embedding.
  have he : MeasurableEmbedding e := by
    apply Continuous.measurableEmbedding
    · exact continuous_pi fun x => continuous_eval_const x.val
    · intro f g h
      apply ContinuousMap.ext
      intro x
      exact congrFun (hD.denseRange_subtypeVal.equalizer f.continuous g.continuous
        (by funext u; exact congrFun h u)) x
  -- Countability permits a common event for the coordinate representatives.
  have hm : AEMeasurable (e ∘ U) P := AEMeasurable.of_eval hU
  exact he.aemeasurable_comp_iff.mp hm

/-- Coordinate a.e. measurability implies continuous-path a.e. measurability;
the countable dense observation argument of [BI-2.1]. -/
theorem aemeasurable_continuousMap_of_eval
    {Ω I S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {U : Ω → C(I, S)}
    (hU : ∀ x, AEMeasurable (fun ω => U ω x) P) : AEMeasurable U P := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  let := hDc.to_subtype
  exact aemeasurable_continuousMap_of_eval_on_dense D hD (fun x => hU x.val)

end PathLaws
