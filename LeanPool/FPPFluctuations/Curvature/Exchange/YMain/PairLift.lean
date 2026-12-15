/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.Probability.Independence.InfinitePi

/-! Lifting a local change to the primary field of one sample in a pair. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

/-- A one-environment change lifts to translated primary coordinates of an independent
pair sample with the same conditional density bound. The lift preserves the `ReadsOutside`
condition needed in the exchange step at `planar.tex`, line 4922 (upstream PF-3). -/
theorem exists_pairLift_localChange (F : Measure ℝ≥0)
    (ν : Bool × RCoord → Measure ℝ≥0) [∀ c, IsProbabilityMeasure (ν c)] (g : Bool) (a : Vertex 1)
    (hν : ∀ x : Edge 1, ν (g, (WeightKind.primary, edgeShift a x)) = F)
    {V : Set (Edge 1)} {C : ℝ≥0∞} (T : LocalChange (fun _ : Edge 1 => F) V C) :
    ∃ T' : LocalChange ν ((fun x : Edge 1 => (g, (WeightKind.primary, edgeShift a x))) '' V) C,
      (∀ (q : PairSample × Fresh) (x : Edge 1),
        T'.toFun q (g, (WeightKind.primary, edgeShift a x)) =
          T.toFun (fun y => q.1 (g, (WeightKind.primary, edgeShift a y)), q.2) x) ∧
      (T.IsDecreasing → T'.IsDecreasing) ∧
      (T.ReadsOutside Vᶜ →
        T'.ReadsOutside ((fun x : Edge 1 => (g, (WeightKind.primary, edgeShift a x))) '' V)ᶜ) := by
  classical
  let embed (x : Edge 1) : Bool × RCoord := (g, (WeightKind.primary, edgeShift a x))
  let pull (z : PairSample) (x : Edge 1) : ℝ≥0 := z (embed x)
  let put (z : PairSample) (w : Config 1) (c : Bool × RCoord) : ℝ≥0 :=
    if c.1 = g ∧ c.2.1 = WeightKind.primary then w ((edgeShift a).symm c.2.2) else z c
  have hembed : Function.Injective embed := fun _ _ h =>
    (edgeShift a).injective (congrArg (fun c : Bool × RCoord => c.2.2) h)
  have hput (z : PairSample) (w : Config 1) (x : Edge 1) : put z w (embed x) = w x := by
    simp [put, embed]
  have hput_else (z : PairSample) (w : Config 1) (c : Bool × RCoord)
      (hc : c ∉ range embed) : put z w c = z c := by
    apply ite_eq_right
    obtain ⟨b, kind, e⟩ := c
    rintro ⟨rfl, rfl⟩
    exact hc ⟨(edgeShift a).symm e, by simp [embed]⟩
  have hput_meas : Measurable (fun q : PairSample × Config 1 => put q.1 q.2) := by
    apply Measurable.of_eval
    intro c
    by_cases hc : c.1 = g ∧ c.2.1 = WeightKind.primary
    · simpa only [put, ite_eq_left hc] using
        (measurable_snd.eval (a := (edgeShift a).symm c.2.2) :
          Measurable (fun q : PairSample × Config 1 => q.2 ((edgeShift a).symm c.2.2)))
    · simpa only [put, ite_eq_right hc] using
        (measurable_fst.eval (a := c) : Measurable (fun q : PairSample × Config 1 => q.1 c))
  have hpull : Measurable pull := Measurable.of_eval fun x => measurable_pi_apply (embed x)
  let change (q : PairSample × Fresh) := put q.1 (T.toFun (pull q.1, q.2))
  have hchange : Measurable change :=
    hput_meas.comp (measurable_fst.prodMk
      (T.measurable_toFun.comp ((hpull.comp measurable_fst).prodMk measurable_snd)))
  have hpres : MeasurePreserving pull (Measure.infinitePi ν)
      (Measure.infinitePi fun _ : Edge 1 => F) := by
    refine ⟨hpull, ?_⟩
    change (Measure.infinitePi ν).map (fun z i => z (embed i)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hembed]
    congr 1
    funext x
    exact hν x
  have hrefill (z y : PairSample) :
      pull (refill (embed '' V) z y) = refill V (pull z) (pull y) := by
    funext x
    change refill (embed '' V) z y (embed x) = refill V (pull z) (pull y) x
    have hm : embed x ∈ embed '' V ↔ x ∈ V := hembed.mem_set_image
    by_cases hx : x ∈ V
    · rw [refill_apply_of_mem _ _ hx]
      exact refill_apply_of_mem z y (hm.mpr hx)
    · rw [refill_apply_of_notMem _ _ hx]
      exact refill_apply_of_notMem z y (mt hm.mp hx)
  have hglue (z y : PairSample) (w : Config 1) :
      put (refill (embed '' V) z y) w = put z w := by
    funext c
    by_cases hc : c ∈ range embed
    · obtain ⟨i, rfl⟩ := hc
      rw [hput, hput]
    · rw [hput_else _ _ _ hc, hput_else _ _ _ hc, refill_apply_of_notMem]
      exact fun ⟨i, _, hi⟩ => hc ⟨i, hi⟩
  have hbase (z y : PairSample) :
      refill (embed '' V) z y = put z (refill V (pull z) (pull y)) := by
    funext c
    by_cases hc : c ∈ range embed
    · obtain ⟨i, rfl⟩ := hc
      rw [hput, ← hrefill]
    · rw [hput_else _ _ _ hc, refill_apply_of_notMem]
      exact fun ⟨i, _, hi⟩ => hc ⟨i, hi⟩
  refine ⟨⟨change, hchange, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q c hc
    by_cases hr : c ∈ range embed
    · obtain ⟨x, rfl⟩ := hr
      change put q.1 _ (embed x) = _
      rw [hput, T.apply_of_notMem _ _ (fun hx => hc ⟨x, hx, rfl⟩)]
    · exact hput_else _ _ _ hr
  · intro z
    let refillSmall (w : Config 1) := refill V (pull z) w
    let changeSmall (q : Config 1 × Fresh) := T.toFun (refillSmall q.1, q.2)
    have hRef : Measurable refillSmall :=
      (measurable_refill V).comp (measurable_const.prodMk measurable_id)
    have hCh : Measurable changeSmall :=
      T.measurable_toFun.comp ((hRef.comp measurable_fst).prodMk measurable_snd)
    have hPut : Measurable (put z) := hput_meas.comp (measurable_const.prodMk measurable_id)
    let pullFresh (q : PairSample × Fresh) := (pull q.1, q.2)
    have hPresFresh : MeasurePreserving pullFresh ((Measure.infinitePi ν).prod freshLaw)
        ((Measure.infinitePi fun _ : Edge 1 => F).prod freshLaw) :=
      hpres.prod (MeasurePreserving.id freshLaw)
    have hLeft : (fun q : PairSample × Fresh => change (refill (embed '' V) z q.1, q.2)) =
        (put z ∘ changeSmall) ∘ pullFresh := by
      funext q
      simp only [change, Function.comp_apply, changeSmall, pullFresh, refillSmall, hrefill, hglue]
    have hRight : refill (embed '' V) z = (put z ∘ refillSmall) ∘ pull := funext (hbase z)
    rw [hLeft, hRight, ← Measure.map_map (hPut.comp hCh) hPresFresh.measurable,
      hPresFresh.map_eq, ← Measure.map_map (hPut.comp hRef) hpull, hpres.map_eq,
      ← Measure.map_map hPut hCh, ← Measure.map_map hPut hRef, ← Measure.map_smul C
      hPut.aemeasurable]
    exact Measure.map_mono (T.cond_map_le (pull z)) hPut
  · intro q x
    exact hput _ _ x
  · intro h q c
    by_cases hc : c ∈ range embed
    · obtain ⟨x, rfl⟩ := hc
      change put q.1 _ (embed x) ≤ _
      rw [hput]
      exact h (pull q.1, q.2) x
    · exact (hput_else _ _ _ hc).le
  · rintro h q q' hu hz _ ⟨x, hx, rfl⟩
    change put q.1 _ (embed x) = put q'.1 _ (embed x)
    rw [hput, hput]
    exact h (pull q.1, q.2) (pull q'.1, q'.2) hu
      (fun i hi => hz (embed i) (not_not_intro ⟨i, not_not.mp hi, rfl⟩)) x hx

end FPPCurvature
