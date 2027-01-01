/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegStop.Cut
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! # The finite partition produced by the stopping rule

The pieces retain their traversal order, their original edges, and the sum of
their reduced costs. The stopping test is required at every nonterminal cut.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regStop_edgeFinset_append {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z) :
    walkEdgeFinset (p.append q) = walkEdgeFinset p ∪ walkEdgeFinset q := by
  classical
  simp only [walkEdgeFinset, Walk.darts_append, List.map_append, List.toFinset_append]

private theorem regStop_edgeFinset_copy {x y x' y' : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
    walkEdgeFinset (p.copy hx hy) = walkEdgeFinset p := by
  simp only [walkEdgeFinset, Walk.darts_copy]

private theorem regStop_edgeFinset_disjoint {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y z)
    (hpq : (p.append q).IsPath) :
    Disjoint (walkEdgeFinset p) (walkEdgeFinset q) := by
  have hn : ((p.darts ++ q.darts).map (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1))).Nodup := by
    apply List.Nodup.of_map Subtype.val
    simpa only [List.map_map, Function.comp_def, ← Walk.darts_append, Walk.edges] using
      hpq.isTrail.edges_nodup
  rw [List.map_append] at hn
  exact List.disjoint_toFinset_iff_disjoint.mpr hn.disjoint

/-- An ordered walk partition with the local properties of each stopping piece. -/
structure RegStopPartition (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (m : ℕ) (D W A : ℝ) {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) where
  /-- Number of pieces in the stopped partition. -/
  size : ℕ
  /-- Successive cut vertices of the partition. -/
  site : Fin (size + 1) → Vertex 1
  /-- Walk between consecutive vertices of the partition. -/
  piece : (l : Fin size) → (latticeGraph 1).Walk (site l.castSucc) (site l.succ)
  first : site 0 = x
  last : site (Fin.last size) = y
  nonempty : 0 < p.length → 0 < size
  size_le : size ≤ p.length
  isPath : ∀ l, (piece l).IsPath
  longitudinal : ∀ l : Fin size, |regStopDx (site l.castSucc) (site l.succ)| ≤ m
  transverse : ∀ l : Fin size, |regTransverse t (site l.castSucc) (site l.succ)| ≤ (D + 1) * W
  loss : ∀ l, -2 * A ≤ regStopCost μ t b ω (piece l)
  exit : ∀ l : Fin size, l.val + 1 < size →
    regStopDx (site l.castSucc) (site l.succ) = m ∨
      regStopSide t W D m (site l.castSucc) (site l.succ) ∨
      regStopCost μ t b ω (piece l) ≤ -A
  edges_subset : ∀ l, walkEdgeFinset (piece l) ⊆ walkEdgeFinset p
  disjoint : Pairwise fun i j => Disjoint (walkEdgeFinset (piece i)) (walkEdgeFinset (piece j))
  cost_sum : ∑ l, regStopCost μ t b ω (piece l) = regStopCost μ t b ω p

private noncomputable def regStop_partition_nil (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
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

private noncomputable def regStop_partition_cons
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
    simp only [piece, Fin.cases_zero, regStop_edgeFinset_copy]
  have he₁ (l : Fin T.size) : walkEdgeFinset (piece l.succ) = walkEdgeFinset (T.piece l) := by
    simp only [piece, Fin.cases_succ, regStop_edgeFinset_copy]
  have hd := regStop_edgeFinset_disjoint p q hpq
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
    rw [regStop_edgeFinset_append]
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
theorem regStop_partition (μ : PtNorm 1) {t b : ℝ} (ht : |t| ≤ 1)
    (hb : |b| ≤ μ.val (pt2 0 1)) (ω : Config 1) {m : ℕ} (hm : 0 < m)
    {D W A : ℝ} (hD : 0 < D) (hW : 2 ≤ W) (hA : 0 < A)
    (hEdge : regStopEdgeBound μ ≤ A) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : p.IsPath) :
    Nonempty (RegStopPartition μ t b ω m D W A p) := by
  generalize he : p.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hz : n = 0
    · have hnil := Walk.length_eq_zero_iff.mp (he.trans hz)
      cases hnil
      exact ⟨regStop_partition_nil μ t b ω m D W A x⟩
    · have hpos : 0 < p.length := by omega
      obtain ⟨i, hi, hiN, h₁, h₂, hc, hex⟩ :=
        regStop_first_cut μ ht hb ω hm hD hW hA hEdge p hpos
      have hs : (p.drop i).length < n := by rw [Walk.drop_length, he]; omega
      obtain ⟨T⟩ := ih (p.drop i).length hs (p.drop i) (hp.drop i) rfl
      have happ := p.append_take_drop_eq i
      refine ⟨happ ▸ regStop_partition_cons (p.take i) (p.drop i) T (happ.symm ▸ hp)
        (by rwa [Walk.take_length, min_eq_left hiN]) h₁ h₂ hc (fun hd => hex ?_)⟩
      rw [Walk.drop_length] at hd
      omega

end FPPLattice
