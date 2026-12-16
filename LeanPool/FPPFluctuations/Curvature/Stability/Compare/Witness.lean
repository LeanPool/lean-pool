/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith

/-! Measurable walk-witness events and first visits to the partition columns. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- A near-minimizing candidate with a cheap band crossing and value close to the threshold. -/
def compareWitnessEvent {ι : Type} {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (μ : PtNorm 1) (t h R d : ℝ) (a : ℤ) (s : ℕ) : Set (Config 1) :=
  {ω | |U ω - Z ω| ≤ d ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d ∧
    ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
      IsBandCrossing a s q ∧ (∀ z ∈ q.support, |lineOffset t h z| ≤ R * scaleW μ s t) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ R * scaleR μ s t}

/-- A candidate admitting substitution in the selected part. -/
def comparePartEvent {ι : Type} {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (μ : PtNorm 1) (t h' B d : ℝ) (l : ℕ) (a b : ℤ) : Set (Config 1) :=
  {ω | |U ω - Z ω| ≤ d ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d ∧
    ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y (tgt k)), wk k = p.append (q.append r) ∧
      x.1 = a ∧ y.1 = b ∧ |lineOffset t h' x| ≤ (B + 2) * scaleW μ l t ∧
      |lineOffset t h' y| ≤ (B + 2) * scaleW μ l t ∧
      -(B * scaleR μ l t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω q}

private theorem compare_measurable_walk_witness {ι : Type} [Countable ι]
    {src tgt : ι → Vertex 1}
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ) (d : ℝ)
    (test : (k : ι) → {x y : Vertex 1} → (latticeGraph 1).Walk (src k) x →
      (latticeGraph 1).Walk x y → (latticeGraph 1).Walk y (tgt k) → Config 1 → Prop)
    (havail : ∀ k, MeasurableSet {ω | avail k ω}) (hval : ∀ k, Measurable (val k))
    (hU : Measurable U) (hZ : Measurable Z)
    (htest : ∀ k x y p q r, MeasurableSet {ω | test k (x := x) (y := y) p q r ω}) :
    MeasurableSet {ω | |U ω - Z ω| ≤ d ∧ ∃ k, avail k ω ∧ val k ω ≤ U ω + d ∧
      ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x) (q : (latticeGraph 1).Walk x y)
        (r : (latticeGraph 1).Walk y (tgt k)), test k p q r ω} := by
  simp only [ofPred_and, ofPred_exists]
  exact (measurableSet_le (show Measurable (fun ω => |U ω - Z ω|) by simpa only [Real.norm_eq_abs,
    Pi.sub_apply] using (hU.sub hZ).norm) measurable_const).inter
    (MeasurableSet.iUnion fun k => (havail k).inter
      ((measurableSet_le (hval k) (hU.add_const d)).inter
        (MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
          MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
          MeasurableSet.iUnion fun r => htest k x y p q r)))

theorem compare_witnessEvent_measurable {ι : Type} [Countable ι] {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (havail : ∀ k, MeasurableSet {ω | avail k ω}) (hval : ∀ k, Measurable (val k))
    (hU : Measurable U) (hZ : Measurable Z)
    (μ : PtNorm 1) (t h R d : ℝ) (a : ℤ) (s : ℕ) :
    MeasurableSet (compareWitnessEvent wk avail val U Z μ t h R d a s) := by
  refine compare_measurable_walk_witness avail val U Z d _ havail hval hU hZ ?_
  intro k x y p q r
  simp only [← and_assoc]
  rw [ofPred_and]
  exact (MeasurableSet.const _).inter
    (measurableSet_le ((Infra.FPP.measurable_walkCost_real q).sub_const _) measurable_const)

theorem compare_partEvent_measurable {ι : Type} [Countable ι] {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (havail : ∀ k, MeasurableSet {ω | avail k ω}) (hval : ∀ k, Measurable (val k))
    (hU : Measurable U) (hZ : Measurable Z)
    (μ : PtNorm 1) (t h' B d : ℝ) (l : ℕ) (a b : ℤ) :
    MeasurableSet (comparePartEvent wk avail val U Z μ t h' B d l a b) := by
  refine compare_measurable_walk_witness avail val U Z d _ havail hval hU hZ ?_
  intro k x y p q r
  change MeasurableSet {ω | wk k = p.append (q.append r) ∧ x.1 = a ∧ y.1 = b ∧
    |lineOffset t h' x| ≤ (B + 2) * scaleW μ l t ∧
    |lineOffset t h' y| ≤ (B + 2) * scaleW μ l t ∧
    -(B * scaleR μ l t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω q}
  simp only [← and_assoc]
  rw [ofPred_and]
  exact (MeasurableSet.const _).inter
    (measurableSet_le measurable_const ((Infra.FPP.measurable_walkCost_real q).sub_const _))

theorem compare_firstHit_piece {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {c c' : ℤ} (hx : x.1 ≤ c) (hcc : c < c') (hy : c' ≤ y.1) (ω : Config 1) :
    let i := firstHitIndex π c
    let j := firstHitIndex π c'
    (π.getVert i).1 = c ∧ (π.getVert j).1 = c' ∧
    ∃ (p : (latticeGraph 1).Walk x (π.getVert i))
      (q : (latticeGraph 1).Walk (π.getVert i) (π.getVert j))
      (r : (latticeGraph 1).Walk (π.getVert j) y),
      π = p.append (q.append r) ∧ (walkCost ω q : ℝ) = segmentCost ω π i j := by
  let i := firstHitIndex π c
  let j := firstHitIndex π c'
  have hij : i ≤ j := by
    apply Nat.le_of_lt
    simpa only [i, j, firstHitIndex, Bool.beq_eq_decide_eq] using reg_firstHit_index_lt π hx hcc hy
  let q := scLargeLowerSegment π hij
  refine ⟨(firstHitIndex_spec π c hx (hcc.le.trans hy)).2.1,
    (firstHitIndex_spec π c' (hx.trans hcc.le) hy).2.1,
    π.take i, q, π.drop j, ?_, ?_⟩
  · have heq : i + (j - i) = j := Nat.add_sub_of_le hij
    have hc : ((π.drop i).getVert (j - i)) = π.getVert j := by rw [Walk.drop_getVert, heq]
    have hdrop := Walk.drop_drop π i (j - i)
    have hdrop' : (π.drop i).drop (j - i) = (π.drop j).copy hc.symm rfl := by
      apply Walk.ext_support
      rw [hdrop, Walk.support_copy, Walk.support_copy]
      exact congrArg (fun n => (π.drop n).support) heq
    have hjoin := Walk.append_take_drop_eq (π.drop i) (j - i)
    change π = (π.take i).append (q.append (π.drop j))
    have hq : q.append (π.drop j) = π.drop i := by
      apply Walk.ext_support
      have hh := congrArg Walk.support hjoin
      rw [Walk.support_append, hdrop', Walk.support_copy] at hh
      simpa only [q, scLargeLowerSegment, Walk.support_append, Walk.support_copy] using hh
    rw [hq, Walk.append_take_drop_eq]
  · unfold q scLargeLowerSegment segmentCost
    rw [Infra.Geodesics.walkCost_copy]
    simp only [walkCost, Walk.darts_take, Walk.darts_drop, NNReal.coe_list_sum, List.map_map]
    rfl

theorem compare_partEvent_of_firstHit {ι : Type} {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (μ : PtNorm 1) (t h' B d : ℝ) (l : ℕ) {c c' : ℤ} {ω : Config 1}
    (k : ι) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk (src k) x) (π : (latticeGraph 1).Walk x y)
    (r : (latticeGraph 1).Walk y (tgt k))
    (hclose : |U ω - Z ω| ≤ d) (hav : avail k ω) (hval : val k ω ≤ U ω + d)
    (hwk : wk k = p.append (π.append r))
    (hx : x.1 ≤ c) (hcc : c < c') (hy : c' ≤ y.1)
    (hx' : |lineOffset t h' (π.getVert (firstHitIndex π c))| ≤ (B + 2) * scaleW μ l t)
    (hy' : |lineOffset t h' (π.getVert (firstHitIndex π c'))| ≤ (B + 2) * scaleW μ l t)
    (hc : -(B * scaleR μ l t) ≤ segmentCost ω π (firstHitIndex π c) (firstHitIndex π c') -
      tangentLine μ t (deriv (slopeCost μ) t)
        (π.getVert (firstHitIndex π c') - π.getVert (firstHitIndex π c))) :
    ω ∈ comparePartEvent wk avail val U Z μ t h' B d l c c' := by
  obtain ⟨hcol, hcol', p', q', r', hπ, hcost⟩ := compare_firstHit_piece π hx hcc hy ω
  refine ⟨hclose, k, hav, hval, _, _, p.append p', q', r'.append r, ?_, hcol, hcol', hx', hy', ?_⟩
  · calc
      _ = p.append (π.append r) := hwk
      _ = p.append ((p'.append (q'.append r')).append r) :=
        congrArg (fun σ => p.append (σ.append r)) hπ
      _ = _ := by simp only [Walk.append_assoc]
  · simpa only [reducedCost, hcost] using hc

end FPPCurvature
