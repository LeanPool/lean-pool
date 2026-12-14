/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Defs

/-!
# Disjoint oriented runs in simple paths

Scan the path with an oriented prefix. A good forward step extends the prefix.
At a defect the prefix becomes one run and scanning resumes with an empty
prefix at the next vertex. Simplicity of the path gives disjointness of the
recorded edge sets, using undirected edges.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation
open SimpleGraph SimpleGraph.Walk

namespace FPPCurvature.Oriented

/-- Finset membership agrees with membership in the list of unordered walk edges. -/
theorem mem_walkEdgeFinset_iff {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) (e : Edge 1) :
    e ∈ walkEdgeFinset γ ↔ e.val ∈ γ.edges := by
  classical
  rw [walkEdgeFinset, List.mem_toFinset, edges_eq_map_darts, List.mem_map, List.mem_map]
  exact ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, congrArg Subtype.val he⟩,
    fun ⟨d, hd, he⟩ => ⟨d, hd, Subtype.ext he⟩⟩

private theorem good_of_mem_walkEdgeFinset (good : Edge 1 → Prop) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : ∀ d ∈ p.darts, good ⟨d.edge, d.edge_mem⟩)
    {e : Edge 1} (he : e ∈ walkEdgeFinset p) : good e := by
  classical
  rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  exact hp d hd

private theorem walkEdgeFinset_disjoint_of_append_isPath {x y v : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (q : (latticeGraph 1).Walk y v) (hpq : (p.append q).IsPath) :
    Disjoint (walkEdgeFinset p) (walkEdgeFinset q) := by
  have hn := edges_nodup_of_support_nodup hpq.support_nodup
  rw [edges_append] at hn
  refine Finset.disjoint_left.2 fun e hp hq => ?_
  exact List.disjoint_left.1 hn.disjoint ((mem_walkEdgeFinset_iff p e).1 hp)
    ((mem_walkEdgeFinset_iff q e).1 hq)

private theorem walkEdgeFinset_subset_union_of_defect {x y z v : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (h : (latticeGraph 1).Adj y z)
    (q : (latticeGraph 1).Walk z v) {B : Finset (Edge 1)} (hB : B ⊆ walkEdgeFinset q) :
    walkEdgeFinset p ∪ B ⊆ walkEdgeFinset (p.append (.cons h q)) := by
  intro e he
  rw [Finset.mem_union] at he
  apply (mem_walkEdgeFinset_iff _ _).2
  rw [edges_append, List.mem_append, edges_cons, List.mem_cons]
  exact he.elim (fun hp => Or.inl ((mem_walkEdgeFinset_iff p e).1 hp))
    (fun hBmem => Or.inr (Or.inr ((mem_walkEdgeFinset_iff q e).1 (hB hBmem))))

private theorem orientedGood_concat (good : Edge 1 → Prop) {x y z : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (h : (latticeGraph 1).Adj y z)
    (hp : ∀ d ∈ p.darts, IsOrientedStep d.fst d.snd ∧ good ⟨d.edge, d.edge_mem⟩)
    (hh : IsOrientedStep y z ∧ good ⟨s(y, z), h⟩) :
    ∀ d ∈ (p.concat h).darts, IsOrientedStep d.fst d.snd ∧ good ⟨d.edge, d.edge_mem⟩ := by
  intro d hd
  rw [darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact hp d hd
  · exact hh

private theorem exists_runChain_of_oriented_prefix (good : Edge 1 → Prop) {y v : Vertex 1}
    (q : (latticeGraph 1).Walk y v) {x : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (hp : ∀ d ∈ p.darts, IsOrientedStep d.fst d.snd ∧ good ⟨d.edge, d.edge_mem⟩)
    (hpq : (p.append q).IsPath) :
    ∃ A : Finset (Edge 1), RunChain x v (defectCount good q) A ∧
      A ⊆ walkEdgeFinset (p.append q) ∧ ∀ e ∈ A, good e := by
  classical
  induction q generalizing x with
  | nil =>
    refine ⟨walkEdgeFinset p, .run p (fun d hd => (hp d hd).1), ?_, ?_⟩
    · rw [append_nil]
    · intro e he
      exact good_of_mem_walkEdgeFinset good p (fun d hd => (hp d hd).2) he
  | @cons y z v h q ih =>
    by_cases hh : IsOrientedStep y z ∧ good ⟨s(y, z), h⟩
    · rw [defectCount_cons_of_good good h q hh, ← concat_append]
      exact ih (p.concat h) (orientedGood_concat good p h hp hh)
        (by rwa [concat_append])
    · have hq : q.IsPath := hpq.of_append_right.of_cons
      obtain ⟨B, hchain, hB, hgood⟩ := ih (.nil : (latticeGraph 1).Walk z z)
        (by intro t ht; exact (List.not_mem_nil ht).elim)
        (by simpa only [nil_append] using hq)
      rw [nil_append] at hB
      have hdisj : Disjoint (walkEdgeFinset p) B :=
        (walkEdgeFinset_disjoint_of_append_isPath p (.cons h q) hpq).mono_right
          (hB.trans fun e he => (mem_walkEdgeFinset_iff _ _).2
            (by rw [edges_cons]; exact List.mem_cons_of_mem _ ((mem_walkEdgeFinset_iff q e).1 he)))
      obtain ⟨d, hd⟩ := exists_eq_add_unitStep4_of_adj h
      have hnext : RunChain (y + unitStep4 d) v (defectCount good q) B :=
        (congrArg (fun z' => RunChain z' v (defectCount good q) B) hd).mp hchain
      rw [defectCount_cons_of_defect good h q hh]
      refine ⟨walkEdgeFinset p ∪ B, .cons p (fun t ht => (hp t ht).1) d hnext hdisj,
        walkEdgeFinset_subset_union_of_defect p h q hB, ?_⟩
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact good_of_mem_walkEdgeFinset good p (fun d hd => (hp d hd).2) he
      · exact hgood e he

/-- A simple path gives a disjoint run chain using only good edges. -/
theorem exists_runChain_of_isPath (good : Edge 1 → Prop) {x v : Vertex 1}
    (γ : (latticeGraph 1).Walk x v) (hγ : γ.IsPath) :
    ∃ A : Finset (Edge 1), RunChain x v (defectCount good γ) A ∧ ∀ e ∈ A, good e := by
  obtain ⟨A, hchain, _, hgood⟩ := exists_runChain_of_oriented_prefix good γ
    (.nil : (latticeGraph 1).Walk x x)
    (by intro t ht; exact (List.not_mem_nil ht).elim)
    (by simpa only [nil_append] using hγ)
  exact ⟨A, hchain, hgood⟩

end FPPCurvature.Oriented
