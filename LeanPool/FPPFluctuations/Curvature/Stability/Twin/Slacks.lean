/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Walks
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI
import LeanPool.FPPFluctuations.Lattice.RegPaths
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The last-left to first-right crossings and simultaneous replacement (pl:2961–2965). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open scoped NNReal BigOperators

private theorem twin_adj_column {x y : Vertex 1} (h : (latticeGraph 1).Adj x y) :
    x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 := by
  rcases CurvatureVariance.Infra.FPP.latticeGraph_adj.1 h with rfl | rfl | ⟨j, rfl | rfl⟩
  all_goals simp only [Prod.fst_add, Prod.fst_sub]; omega

/-- The subwalk between its last left-face visit and its first right-face visit stays in the
slab and uses no vertical edge on either face. -/
theorem twin_exists_slab_segment {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    {a b : ℤ} (hx : x.1 ≤ a) (hab : a < b) (hy : b ≤ y.1) :
    let i := firstHitIndex p a
    let j := firstHitIndex p b
    ∃ (k : ℕ) (hkj : k ≤ j), i ≤ k ∧ j ≤ p.length ∧ (p.getVert k).1 = a ∧ (p.getVert j).1 = b ∧
      IsStripWalk a b (scLargeLowerSegment p hkj) := by
  let i := firstHitIndex p a
  let j := firstHitIndex p b
  have ha := firstHitIndex_spec p a hx (hab.le.trans hy)
  have hb := firstHitIndex_spec p b (hx.trans hab.le) hy
  have hij : i < j := by
    simpa only [i, j, firstHitIndex, Bool.beq_eq_decide_eq] using reg_firstHit_index_lt p hx hab hy
  let k := Nat.findGreatest (fun r => (p.getVert r).1 = a) j
  have hkj : k ≤ j := Nat.findGreatest_le j
  have hik : i ≤ k := Nat.le_findGreatest hij.le ha.2.1
  have hk : (p.getVert k).1 = a :=
    Nat.findGreatest_spec (P := fun r => (p.getVert r).1 = a) hij.le ha.2.1
  have hbefore (r : ℕ) (hr : r < j) : (p.getVert r).1 < b := by
    induction r with
    | zero => simpa only [Walk.getVert_zero] using hx.trans_lt hab
    | succ r ih =>
      have hstep := (twin_adj_column (p.adj_getVert_succ (i := r) (by omega))).2
      have hprev := ih (by omega)
      have hne := hb.2.2 (r + 1) hr
      omega
  have hafter (r : ℕ) (hkr : k < r) (hrj : r ≤ j) : a < (p.getVert r).1 := by
    refine Nat.decreasingInduction' (m := r) (n := j) ?_ hrj (hb.2.1 ▸ hab)
    intro l hlj hrl hnext
    have hstep := (twin_adj_column (p.adj_getVert_succ (i := l) (by omega))).2
    have hne : (p.getVert l).1 ≠ a :=
      (Nat.findGreatest_eq_iff.1 (show Nat.findGreatest (fun s => (p.getVert s).1 = a) j = k
        from rfl)).2.2 (show k < l by omega) hlj.le
    omega
  have hcols (r : ℕ) (hkr : k ≤ r) (hrj : r ≤ j) : a ≤ (p.getVert r).1 ∧ (p.getVert r).1 ≤ b := by
    constructor
    · rcases hkr.eq_or_lt with rfl | hkr
      · exact hk.ge
      · exact (hafter r hkr hrj).le
    · rcases hrj.eq_or_lt with rfl | hrj
      · exact hb.2.1.le
      · exact (hbefore r hrj).le
  refine ⟨k, hkj, hik, hb.1, hk, hb.2.1, ?_⟩
  intro d hd
  rw [scLargeLowerSegment, Walk.darts_copy, Walk.darts_take, Walk.darts_drop,
    List.mem_iff_getElem] at hd
  obtain ⟨r, hr, hrd⟩ := hd
  have hlen : r < j - k := by
    rw [List.length_take] at hr
    exact hr.trans_le (min_le_left _ _)
  have hr' : k + r < p.darts.length := by
    rw [Walk.length_darts]
    omega
  have hrd' : getElem p.darts (k + r) hr' = d := by
    simpa only [List.getElem_take, List.getElem_drop] using hrd
  rw [Walk.darts_getElem_eq_getVert] at hrd'
  rw [← hrd']
  change _ ∧ ¬ ∃ c ∈ ({a, b} : Set ℤ), ∀ z ∈ s(p.getVert (k + r), p.getVert (k + r + 1)), z.1 = c
  constructor
  · intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hcols _ (by omega) (by omega)
    · exact hcols _ (by omega) (by omega)
  · rintro ⟨c, hc, hface⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · have h := hface _ (Sym2.mem_mk_right _ _)
      exact (hafter _ (by omega) (by omega)).ne' h
    · have h := hface _ (Sym2.mem_mk_left _ _)
      exact (hbefore _ (by omega)).ne h

/-- Each vertex of an indexed segment belongs to the original walk. -/
theorem twin_segment_support_subset {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    {i j : ℕ} (hij : i ≤ j) :
    (scLargeLowerSegment p hij).support ⊆ p.support := by
  unfold scLargeLowerSegment
  rw [Walk.support_copy]
  rw [Walk.support_take, Walk.drop_support_eq_support_drop_min]
  exact fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem twin_walkCost_segment {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) {i j : ℕ} (hij : i ≤ j) :
    (walkCost ω (scLargeLowerSegment p hij) : ℝ) = segmentCost ω p i j := by
  rw [scLargeLowerSegment, Infra.Geodesics.walkCost_copy]
  simp only [segmentCost, walkCost, Walk.darts_take, Walk.darts_drop, NNReal.coe_list_sum,
  List.map_map]
  rfl

/-- Simultaneous replacements save the sum of the individual cost differences. The full
walk is allowed to be a plane walk, as in the full-length lower-tail estimate. -/
theorem twin_exists_saving_walk {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) (m : ℕ) (left right : ℕ → ℕ) (hzero : right 0 = 0)
    (hl : ∀ i, right i ≤ left i) (hr : ∀ i, left i ≤ right (i + 1))
    (hfinal : right m ≤ p.length)
    (q : (i : ℕ) → (latticeGraph 1).Walk (p.getVert (left i)) (p.getVert (right (i + 1)))) :
    ∃ p' : (latticeGraph 1).Walk x y, (walkCost ω p' : ℝ) =
      walkCost ω p - ∑ i ∈ Finset.range m,
        (segmentCost ω p (left i) (right (i + 1)) - (walkCost ω (q i) : ℝ)) := by
  let saving (i : ℕ) := segmentCost ω p (left i) (right (i + 1)) - (walkCost ω (q i) : ℝ)
  let newPrefix : (j : ℕ) → (latticeGraph 1).Walk x (p.getVert (right j)) :=
    Nat.rec (p.take (right 0))
      (fun j pre => pre.append ((scLargeLowerSegment p (hl j)).append (q j)))
  have hc : ∀ j, (walkCost ω (newPrefix j) : ℝ) =
      segmentCost ω p 0 (right j) - ∑ i ∈ Finset.range j, saving i := by
    intro j
    induction j with
    | zero =>
      change (walkCost ω (p.take (right 0)) : ℝ) = _
      simp only [walkCost, Walk.darts_take, hzero, NNReal.coe_zero,
        Finset.range_zero, Finset.sum_empty, sub_zero, segmentCost, Nat.sub_zero,
        List.drop_zero, List.take_zero, List.map_nil, List.sum_nil]
    | succ j ih =>
      simp only [newPrefix, walkCost_append, NNReal.coe_add, ih, twin_walkCost_segment,
        Finset.sum_range_succ, saving]
      have h₁ := segmentCost_add ω p (Nat.zero_le (right j)) (hl j)
      have h₂ := segmentCost_add ω p (Nat.zero_le (left j)) (hr j)
      linarith only [h₁, h₂]
  let tail := p.drop (right m)
  refine ⟨(newPrefix m).append tail, ?_⟩
  have ht : (walkCost ω tail : ℝ) = segmentCost ω p (right m) p.length := by
    simp only [tail, segmentCost, walkCost, Walk.darts_drop, ← Walk.length_darts, ←
    List.length_drop,
      List.take_length, NNReal.coe_list_sum, List.map_map]
    rfl
  rw [walkCost_append, NNReal.coe_add, hc, ht]
  change segmentCost ω p 0 (right m) - (∑ i ∈ Finset.range m, saving i) +
    segmentCost ω p (right m) p.length = _
  have h := segmentCost_add ω p (Nat.zero_le (right m)) hfinal
  rw [segmentCost_zero_length] at h
  linarith only [h]

/-- A set of pieces admitting improvements of size `gap` spends at least its cardinality
times `gap` out of the full crossing's available cost saving. -/
theorem twin_card_saving_le {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (ω : Config 1) (m : ℕ) (left right : ℕ → ℕ) (hzero : right 0 = 0)
    (hl : ∀ i, right i ≤ left i) (hr : ∀ i, left i ≤ right (i + 1))
    (hfinal : right m ≤ p.length) (S : Finset ℕ) (hS : S ⊆ Finset.range m)
    (gap bound : ℝ)
    (hsave : ∀ i ∈ S, ∃ q : (latticeGraph 1).Walk (p.getVert (left i)) (p.getVert (right (i + 1))),
      gap ≤ segmentCost ω p (left i) (right (i + 1)) - (walkCost ω q : ℝ))
    (hbound : ∀ q : (latticeGraph 1).Walk x y, (walkCost ω p : ℝ) - walkCost ω q ≤ bound) :
    (S.card : ℝ) * gap ≤ bound := by
  classical
  have hchoices (i : ℕ) :
      ∃ q : (latticeGraph 1).Walk (p.getVert (left i)) (p.getVert (right (i + 1))),
        (if i ∈ S then gap else 0) ≤
          segmentCost ω p (left i) (right (i + 1)) - (walkCost ω q : ℝ) := by
    by_cases hi : i ∈ S
    · simpa only [ite_eq_left hi] using hsave i hi
    · refine ⟨scLargeLowerSegment p (hr i), ?_⟩
      rw [twin_walkCost_segment, sub_self, ite_eq_right hi]
  choose q hq using hchoices
  obtain ⟨p', hp'⟩ := twin_exists_saving_walk p ω m left right hzero hl hr hfinal q
  calc
    (S.card : ℝ) * gap = ∑ i ∈ S, (if i ∈ S then gap else 0) := by
      rw [Finset.sum_congr rfl (fun i hi => ite_eq_left hi), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range m, (if i ∈ S then gap else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ hi => by rw [ite_eq_right hi]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hq i
    _ = (walkCost ω p : ℝ) - walkCost ω p' := by rw [hp']; ring
    _ ≤ bound := hbound p'

end FPPCurvature
