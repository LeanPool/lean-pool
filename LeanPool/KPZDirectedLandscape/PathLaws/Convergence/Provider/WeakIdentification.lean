/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.Compact
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt

/-! # Weak identification -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

open Classical in
/-- Tightness and dense finite evaluation convergence identify continuous path laws;
the uniqueness step is `eq_of_finset_eval_map_eq_on_dense`. -/
theorem tendsto_compact_path_laws_of_tight_of_dense_fdd
    {I S : Type*} [MetricSpace I] [CompactSpace I] [SecondCountableTopology I]
    [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (Q : ℕ → ProbabilityMeasure C(I, S)) (P : ProbabilityMeasure C(I, S))
    (D : Set I) (hD : Dense D)
    (ht : IsTightMeasureSet (range (fun n ↦ (Q n : Measure C(I, S)))))
    (hf : ∀ F : Finset D,
      Tendsto (fun n ↦ (Q n).map (fun f (u : F) ↦ f u.val.val)) atTop
        (𝓝 (P.map (fun f (u : F) ↦ f u.val.val)))) :
    Tendsto Q atTop (𝓝 P) := by
  -- Prokhorov gives a compact closure containing the sequence.
  have hc : IsCompact (closure (range Q)) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa only [Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht)
  apply hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro R _ hR
  -- Continuous mapping identifies every finite evaluation of a cluster point.
  have hm (F : Finset D) :
      R.map (fun f (u : F) => f u.val.val) = P.map (fun f (u : F) => f u.val.val) := by
    have he : Continuous (fun f : C(I, S) => fun u : F => f u.val.val) :=
      continuous_pi fun u => continuous_eval_const u.val.val
    have hp := hR.map (ProbabilityMeasure.continuous_map he).continuousAt
      (tendsto_map'_iff.mpr (hf F))
    exact eq_of_nhds_neBot hp
  -- The prescribed dense evaluations determine the cluster law.
  apply Subtype.ext
  apply eq_of_finset_eval_map_eq_on_dense R.toMeasure P.toMeasure D hD
  intro F
  exact congrArg ProbabilityMeasure.toMeasure (hm F)

open Classical in
/-- Billingsley, Theorem 7.1: tightness and finite evaluation convergence identify
convergence of continuous path laws. -/
theorem tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider :
    ∀ (a b : ℝ) (Q : ℕ → ProbabilityMeasure C(Icc a b, ℝ))
      (P : ProbabilityMeasure C(Icc a b, ℝ)),
      IsTightMeasureSet (range (fun n ↦ (Q n : Measure C(Icc a b, ℝ)))) →
      (∀ A : Finset (Icc a b),
        Tendsto (fun n ↦ (Q n).map (fun f (u : A) ↦ f u)) atTop
          (𝓝 (P.map (fun f (u : A) ↦ f u)))) →
      Tendsto Q atTop (𝓝 P) := by
  intro a b Q P ht hf
  apply tendsto_compact_path_laws_of_tight_of_dense_fdd Q P univ dense_univ ht
  intro F
  -- Reindex the marginal over a finite subset of the whole interval.
  let A : Finset (Icc a b) := F.image (fun u => u.val)
  let r : (A → ℝ) → (F → ℝ) := fun w u =>
    w ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
  have hr : Continuous r := continuous_pi fun _ => continuous_apply _
  have he : Measurable (fun f : C(Icc a b, ℝ) => fun u : A => f u) :=
    .of_eval fun u => ContinuousMap.measurable_eval (u : Icc a b)
  have hmap (M : ProbabilityMeasure C(Icc a b, ℝ)) :
      (M.map (fun f (u : A) => f u)).map r =
        M.map (fun f (u : F) => f u.val.val) := by
    apply Subtype.ext
    change ((M.map (fun f (u : A) => f u)).map r).toMeasure =
      (M.map (fun f (u : F) => f u.val.val)).toMeasure
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr.measurable he,
      Function.comp_def, r]
  have h := (ProbabilityMeasure.continuous_map hr).continuousAt.tendsto.comp (hf A)
  simpa only [Function.comp_def, hmap] using h

end PathLaws
