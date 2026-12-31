/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.RegStop.Partition
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Stopping rule for the all-walk estimate on the slope chart `|t| ≤ 5 / 4`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem allWalk_adj_bounds {t : ℝ} (ht : |t| ≤ 5 / 4) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    |regStopDx x y| ≤ 1 ∧ |regTransverse t x y| ≤ 3 := by
  have ha := (latticeGraph_adj_iff x y).mp h
  have h₁ : |x.1 - y.1| ≤ 1 := by have := abs_nonneg (vtxY x - vtxY y); omega
  have h₂ : |vtxY x - vtxY y| ≤ 1 := by have := abs_nonneg (x.1 - y.1); omega
  have hb₁ : |regStopDx x y| ≤ 1 := by
    unfold regStopDx
    rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h₁
  have hb₂ : |(y.2 0 : ℝ) - (x.2 0 : ℝ)| ≤ 1 := by
    rw [abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h₂
  refine ⟨hb₁, ?_⟩
  have he : |t * regStopDx x y| ≤ 5 / 4 := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul ht hb₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
  change |(y.2 0 : ℝ) - (x.2 0 : ℝ) - t * regStopDx x y| ≤ 3
  exact (abs_sub _ _).trans (by linarith only [hb₂, he])

/-- The fixed constant used to bound the decrease of reduced cost on one edge. -/
@[expose] noncomputable def allWalkEdgeBound (μ : PtNorm 1) : ℝ :=
  slopeCost μ 0 + 5 * μ.val (pt2 0 1)

private theorem allWalk_linear_edge_le (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 5 / 4)
    (hb : |b| ≤ μ.val (pt2 0 1)) {x y : Vertex 1} (h : (latticeGraph 1).Adj x y) :
    regLinear μ t b x y ≤ allWalkEdgeBound μ := by
  obtain ⟨h₁, h₂⟩ := allWalk_adj_bounds ht h
  have hL : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
  have hg₁ := (le_abs_self (slopeCost μ t - slopeCost μ 0)).trans
    (abs_slopeCost_sub_le μ t 0)
  rw [sub_zero] at hg₁
  have hg₂ := mul_le_mul_of_nonneg_left ht hL
  rw [regLocal_linear_eq]
  change slopeCost μ t * regStopDx x y + b * regTransverse t x y ≤ _
  have htime := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) hg
  rw [mul_one] at htime
  have htrans : b * regTransverse t x y ≤ μ.val (pt2 0 1) * 3 := (le_abs_self (b * regTransverse t x
    y)).trans (by
    rw [abs_mul]
    exact mul_le_mul hb h₂ (abs_nonneg _) hL)
  unfold allWalkEdgeBound
  linarith only [hg₁, hg₂, htime, htrans, hL]

private theorem allWalk_take_cost_step (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 5 / 4)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) {i : ℕ} (hi : i < p.length) :
    regStopCost μ t b ω (p.take i) - allWalkEdgeBound μ ≤
      regStopCost μ t b ω (p.take (i + 1)) := by
  have hadj := p.adj_getVert_succ hi
  rw [Walk.take_add_eq, regStop_cost_copy, regStop_cost_append]
  have hw : 0 ≤ (walkCost ω ((p.drop i).take 1) : ℝ) := NNReal.coe_nonneg _
  have heq : (p.drop i).getVert 1 = p.getVert (i + 1) := Walk.drop_getVert p i 1
  have hlin := allWalk_linear_edge_le μ ht hb hadj
  rw [← heq] at hlin
  unfold regStopCost at *
  linarith only [hw, hlin]

private theorem allWalk_dx_step_bound {x y z : Vertex 1} {m : ℕ}
    (hp : |regStopDx x y| < m) (hs : |regStopDx y z| ≤ 1) :
    |regStopDx x z| ≤ m := by
  have hp' : |y.1 - x.1| < (m : ℤ) := by
    rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast] at hp
    exact_mod_cast hp
  have hs' : |z.1 - y.1| ≤ (1 : ℤ) := by
    rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs] at hs
    exact_mod_cast hs
  have hsum : z.1 - x.1 = (y.1 - x.1) + (z.1 - y.1) := by omega
  have h : |z.1 - x.1| ≤ (m : ℤ) := by
    rw [hsum]
    exact (abs_add_le ..).trans (by omega)
  rw [regStopDx, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_natCast]
  exact_mod_cast h

/-- A nonempty cut has controlled displacement and loss, and satisfies a stopping test
if there is a remaining part of the walk. -/
private theorem allWalk_first_cut (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 5 / 4)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {m : ℕ} (hm : 0 < m)
    {D W A : ℝ} (hD : 0 < D) (hW : 3 ≤ W) (hA : 0 < A)
    (hEdge : allWalkEdgeBound μ ≤ A) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : 0 < p.length) :
    ∃ i : ℕ, 0 < i ∧ i ≤ p.length ∧
      |regStopDx x (p.getVert i)| ≤ m ∧
      |regTransverse t x (p.getVert i)| ≤ (D + 1) * W ∧
      -2 * A ≤ regStopCost μ t b ω (p.take i) ∧
      (i < p.length → regStopDx x (p.getVert i) = m ∨
        regStopSide t W D m x (p.getVert i) ∨ regStopCost μ t b ω (p.take i) ≤ -A) := by
  classical
  let hit (i : ℕ) :=
    (m : ℝ) ≤ |regStopDx x (p.getVert i)| ∨ D * W ≤ |regTransverse t x (p.getVert i)| ∨
      regStopCost μ t b ω (p.take i) ≤ -A ∨ i = p.length
  have hex : ∃ i, i ≤ p.length ∧ hit i := ⟨p.length, le_rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  let i := Nat.find hex
  have hi : i ≤ p.length ∧ hit i := Nat.find_spec hex
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDW : 0 < D * W := mul_pos hD (by linarith only [hW])
  have hi₀ : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    have hhit := hi.2
    rw [hz] at hhit
    have hn : regStopCost μ t b ω (p.take 0) = 0 := by
      rw [Walk.take_zero, regStop_cost_copy, regStop_cost_nil]
    rcases hhit with hdx | htr | hcost | hlen
    · simp only [Walk.getVert_zero, regStopDx, sub_self, abs_zero] at hdx
      exact hmR.not_ge hdx
    · simp only [Walk.getVert_zero, regTransverse, sub_self, mul_zero, abs_zero] at htr
      exact hDW.not_ge htr
    · rw [hn] at hcost
      linarith only [hA, hcost]
    · omega
  let j := i - 1
  have hj : j < i := by dsimp [j]; omega
  have hji : j + 1 = i := by dsimp [j]; omega
  have hpre : ¬hit j := fun hj' => Nat.find_min hex hj ⟨hj.le.trans hi.1, hj'⟩
  have hdx : |regStopDx x (p.getVert j)| < m :=
    lt_of_not_ge fun h => hpre (Or.inl h)
  have htr : |regTransverse t x (p.getVert j)| < D * W :=
    lt_of_not_ge fun h => hpre (Or.inr (Or.inl h))
  have hc : -A < regStopCost μ t b ω (p.take j) :=
    lt_of_not_ge fun h => hpre (Or.inr (Or.inr (Or.inl h)))
  have hjlen := hj.trans_le hi.1
  obtain ⟨hstep₁, hstep₂⟩ := allWalk_adj_bounds ht (p.adj_getVert_succ hjlen)
  have hstep₃ := allWalk_take_cost_step μ ht hb ω p hjlen
  rw [hji] at hstep₁ hstep₂ hstep₃
  have hlong := allWalk_dx_step_bound hdx hstep₁
  refine ⟨i, hi₀, hi.1, hlong, ?_, by linarith only [hstep₃, hc, hEdge], fun hl => ?_⟩
  · rw [regLocal_transverse_add t x (p.getVert j) (p.getVert i), add_mul, one_mul]
    exact (abs_add_le ..).trans (by linarith only [htr, hstep₂, hW])
  · rcases hi.2 with hexit | htrans | hcheap | hlast
    · rcases abs_choice (regStopDx x (p.getVert i)) with he | he
      · exact Or.inl (by linarith only [he, hexit, hlong])
      · exact Or.inr (Or.inl (Or.inr (by linarith only [he, hexit, hlong])))
    · exact Or.inr (Or.inl (Or.inl htrans))
    · exact Or.inr (Or.inr hcheap)
    · exact (hl.ne hlast).elim

private theorem allWalk_edgeFinset_append {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z) :
    walkEdgeFinset (p.append q) = walkEdgeFinset p ∪ walkEdgeFinset q := by
  classical
  simp only [walkEdgeFinset, Walk.darts_append, List.map_append, List.toFinset_append]

private theorem allWalk_edgeFinset_copy {x y x' y' : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
    walkEdgeFinset (p.copy hx hy) = walkEdgeFinset p := by
  simp only [walkEdgeFinset, Walk.darts_copy]

private theorem allWalk_edgeFinset_disjoint {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z)
    (hpq : (p.append q).IsPath) :
    Disjoint (walkEdgeFinset p) (walkEdgeFinset q) := by
  have hn : ((p.darts ++ q.darts).map (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1))).Nodup := by
    apply List.Nodup.of_map Subtype.val
    simpa only [List.map_map, Function.comp_def, ← Walk.darts_append, Walk.edges] using
      hpq.isTrail.edges_nodup
  rw [List.map_append] at hn
  exact List.disjoint_toFinset_iff_disjoint.mpr hn.disjoint

private noncomputable def allWalk_partition_nil (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (m : ℕ) (D W A : ℝ) (x : Vertex 1) :
    RegStopPartition μ t b ω m D W A (Walk.nil : (latticeGraph 1).Walk x x) where
  size := 0
  site := fun _ => x
  piece := Fin.elim0
  first := rfl
  last := rfl
  nonempty := fun h => (Nat.lt_irrefl 0 h).elim
  size_le := Nat.zero_le _
  isPath := fun l => l.elim0
  longitudinal := fun l => l.elim0
  transverse := fun l => l.elim0
  loss := fun l => l.elim0
  exit := fun l => l.elim0
  edges_subset := fun l => l.elim0
  disjoint := fun i => i.elim0
  cost_sum := by rw [Fin.sum_univ_zero, regStop_cost_nil]

private noncomputable def allWalk_partition_cons
    {μ : PtNorm 1} {t b : ℝ} {ω : Config 1} {m : ℕ} {D W A : ℝ}
    {x y z : Vertex 1} (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z)
    (T : RegStopPartition μ t b ω m D W A q)
    (hpq : (p.append q).IsPath) (hp : 0 < p.length)
    (h₁ : |regStopDx x y| ≤ m) (h₂ : |regTransverse t x y| ≤ (D + 1) * W)
    (hc : -2 * A ≤ regStopCost μ t b ω p)
    (hex : 0 < q.length → regStopDx x y = m ∨
      regStopSide t W D m x y ∨ regStopCost μ t b ω p ≤ -A) :
    RegStopPartition μ t b ω m D W A (p.append q) := by
  classical
  let site : Fin (T.size + 2) → Vertex 1 := Fin.cons x T.site
  have hstart : site (0 : Fin (T.size + 1)).castSucc = x := Fin.cons_zero ..
  have hjoin : site (0 : Fin (T.size + 1)).succ = y := (Fin.cons_succ ..).trans T.first
  have hleft (l : Fin T.size) : site l.succ.castSucc = T.site l.castSucc := by
    rw [Fin.castSucc_succ]
    exact Fin.cons_succ ..
  have hright (l : Fin T.size) : site l.succ.succ = T.site l.succ := Fin.cons_succ ..
  let piece : (l : Fin (T.size + 1)) → (latticeGraph 1).Walk (site l.castSucc) (site l.succ) :=
    Fin.cases (p.copy hstart.symm hjoin.symm)
      (fun l => (T.piece l).copy (hleft l).symm (hright l).symm)
  have he₀ : walkEdgeFinset (piece 0) = walkEdgeFinset p := by
    simp only [piece, Fin.cases_zero, allWalk_edgeFinset_copy]
  have he₁ (l : Fin T.size) : walkEdgeFinset (piece l.succ) = walkEdgeFinset (T.piece l) := by
    simp only [piece, Fin.cases_succ, allWalk_edgeFinset_copy]
  have hd := allWalk_edgeFinset_disjoint p q hpq
  have hsubset (l : Fin T.size) := T.edges_subset l
  refine {
    size := T.size + 1
    site := site
    piece := piece
    first := Fin.cons_zero ..
    last := by rw [← Fin.succ_last]; exact (Fin.cons_succ ..).trans T.last
    nonempty := fun _ => Nat.zero_lt_succ _
    size_le := by rw [Walk.length_append]; have := T.size_le; omega
    isPath := ?_
    longitudinal := ?_
    transverse := ?_
    loss := ?_
    exit := ?_
    edges_subset := ?_
    disjoint := ?_
    cost_sum := ?_ }
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp only [piece, Fin.cases_zero, Walk.isPath_copy]
      exact hpq.of_append_left
    · simpa only [piece, Fin.cases_succ, Walk.isPath_copy] using T.isPath i
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa only [hstart, hjoin] using h₁
    · simpa only [hleft, hright] using T.longitudinal i
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa only [hstart, hjoin] using h₂
    · simpa only [hleft, hright] using T.transverse i
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa only [piece, Fin.cases_zero, regStop_cost_copy] using hc
    · simpa only [piece, Fin.cases_succ, regStop_cost_copy] using T.loss i
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · intro hl
      have hq : 0 < q.length := by have := T.size_le; simp only [Fin.val_zero] at hl; omega
      simpa only [hstart, hjoin, piece, Fin.cases_zero, regStop_cost_copy] using hex hq
    · intro hl
      have hi : i.val + 1 < T.size := by simp only [Fin.val_succ] at hl; omega
      simpa only [hleft, hright, piece, Fin.cases_succ, regStop_cost_copy] using T.exit i hi
  · intro l
    rw [allWalk_edgeFinset_append]
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [he₀]; exact Finset.subset_union_left
    · rw [he₁]; exact (hsubset i).trans Finset.subset_union_right
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      change Disjoint (walkEdgeFinset (piece 0)) (walkEdgeFinset (piece j.succ))
      rw [he₀, he₁]
      exact hd.mono_right (hsubset j)
    · intro j
      refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · change Disjoint (walkEdgeFinset (piece i.succ)) (walkEdgeFinset (piece 0))
        rw [he₁, he₀]
        exact hd.symm.mono_left (hsubset i)
      · change Disjoint (walkEdgeFinset (piece i.succ)) (walkEdgeFinset (piece j.succ))
        rw [he₁, he₁]
        exact T.disjoint (fun he => h (congrArg Fin.succ he))
  · rw [Fin.sum_univ_succ, regStop_cost_append]
    simp only [piece, Fin.cases_zero, Fin.cases_succ, regStop_cost_copy, T.cost_sum]

/-- Cutting a self-avoiding walk repeatedly gives an ordered finite partition. -/
theorem allWalk_partition (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 5 / 4)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {m : ℕ} (hm : 0 < m)
    {D W A : ℝ} (hD : 0 < D) (hW : 3 ≤ W) (hA : 0 < A)
    (hEdge : allWalkEdgeBound μ ≤ A) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : p.IsPath) :
    Nonempty (RegStopPartition μ t b ω m D W A p) := by
  generalize he : p.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hz : n = 0
    · have hnil := Walk.length_eq_zero_iff.mp (he.trans hz)
      cases hnil
      exact ⟨allWalk_partition_nil μ t b ω m D W A x⟩
    · have hpos : 0 < p.length := by omega
      obtain ⟨i, hi, hiN, h₁, h₂, hc, hex⟩ :=
        allWalk_first_cut μ ht hb ω hm hD hW hA hEdge p hpos
      have hs : (p.drop i).length < n := by rw [Walk.drop_length, he]; omega
      obtain ⟨T⟩ := ih (p.drop i).length hs (p.drop i) (hp.drop i) rfl
      have happ := p.append_take_drop_eq i
      refine ⟨happ ▸ allWalk_partition_cons (p.take i) (p.drop i) T (happ.symm ▸ hp)
        (by rwa [Walk.take_length, min_eq_left hiN]) h₁ h₂ hc (fun hd => hex ?_)⟩
      rw [Walk.drop_length] at hd
      omega

end FPPCurvature
