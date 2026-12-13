/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.CoreClassification
import Lean.Elab.Tactic.Omega

/-!
# Explicit paths and lengths in the three core families

The theta cycle is split into two actual paths in the original graph. Together
with its chord these are three internally disjoint, edge-disjoint paths. Cycle
and bridge lengths are ordinary walk lengths, not lengths in a contracted graph.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph CycleDecomposition

variable {V : Type} {G : SimpleGraph V}

namespace Theta

/-- The initial part of the cycle up to the second branch vertex. -/
noncomputable def firstArm (T : Theta G) : G.Walk T.start T.finish := by
  classical
  exact T.cycle.takeUntil T.finish T.finish_mem

/-- The rest of the cycle in reverse, giving a path with the same endpoints. -/
noncomputable def secondArm (T : Theta G) : G.Walk T.start T.finish := by
  classical
  exact (T.cycle.dropUntil T.finish T.finish_mem).reverse

theorem cycle_split (T : Theta G) :
    T.firstArm.append T.secondArm.reverse = T.cycle := by
  classical
  simp only [firstArm, secondArm, Walk.reverse_reverse, Walk.take_spec]

theorem firstArm_isPath (T : Theta G) : T.firstArm.IsPath := by
  classical
  exact T.cycle_isCycle.isPath_takeUntil T.finish_mem

theorem secondArm_isPath (T : Theta G) : T.secondArm.IsPath := by
  have hcycle : (T.firstArm.append T.secondArm.reverse).IsCycle :=
    T.cycle_split.symm ▸ T.cycle_isCycle
  have hpath := hcycle.isPath_of_append_right (Walk.not_nil_of_ne T.distinct)
  exact T.secondArm.isPath_reverse_iff.mp hpath

theorem arms_meet (T : Theta G) (v : V)
    (h1 : v ∈ T.firstArm.support) (h2 : v ∈ T.secondArm.support) :
    v = T.start ∨ v = T.finish := by
  by_contra hn
  have hva : v ≠ T.start := fun h => hn (Or.inl h)
  have hvb : v ≠ T.finish := fun h => hn (Or.inr h)
  have hcycle : (T.firstArm.append T.secondArm.reverse).IsCycle :=
    T.cycle_split.symm ▸ T.cycle_isCycle
  have hnodup := hcycle.support_nodup
  rw [Walk.tail_support_append, List.nodup_append'] at hnodup
  have htail1 : v ∈ T.firstArm.support.tail :=
    (T.firstArm.mem_support_iff.mp h1).resolve_left hva
  have hrev : v ∈ T.secondArm.reverse.support := by simpa using h2
  have htail2 : v ∈ T.secondArm.reverse.support.tail :=
    (T.secondArm.reverse.mem_support_iff.mp hrev).resolve_left hvb
  exact List.disjoint_left.mp hnodup.2.2 htail1 htail2

theorem arms_edge_disjoint (T : Theta G) :
    Disjoint (walkGraph T.firstArm) (walkGraph T.secondArm) := by
  have hcycle : (T.firstArm.append T.secondArm.reverse).IsCycle :=
    T.cycle_split.symm ▸ T.cycle_isCycle
  have hd := (Walk.isTrail_append _ _).mp hcycle.isTrail |>.2.2
  have hgraphs := (walkGraph_disjoint_iff _ _).mpr hd
  simpa only [walkGraph_reverse] using hgraphs

theorem firstArm_support_subset (T : Theta G) : T.firstArm.support ⊆ T.cycle.support := by
  classical
  exact T.cycle.support_takeUntil_subset_support T.finish_mem

theorem secondArm_support_subset (T : Theta G) : T.secondArm.support ⊆ T.cycle.support := by
  classical
  intro v hv
  have hdrop : v ∈ (T.cycle.dropUntil T.finish T.finish_mem).support := by
    simpa [secondArm] using hv
  exact T.cycle.support_dropUntil_subset_support T.finish_mem hdrop

theorem firstArm_chord_meet (T : Theta G) (v : V)
    (ha : v ∈ T.firstArm.support) (hc : v ∈ T.chord.support) :
    v = T.start ∨ v = T.finish := T.meet v hc (T.firstArm_support_subset ha)

theorem secondArm_chord_meet (T : Theta G) (v : V)
    (ha : v ∈ T.secondArm.support) (hc : v ∈ T.chord.support) :
    v = T.start ∨ v = T.finish := T.meet v hc (T.secondArm_support_subset ha)

theorem cycle_graph_split (T : Theta G) :
    walkGraph T.cycle = walkGraph T.firstArm ⊔ walkGraph T.secondArm := by
  rw [← T.cycle_split, walkGraph_append, walkGraph_reverse]

theorem chord_arms_edge_disjoint (T : Theta G) :
    Disjoint (walkGraph T.chord) (walkGraph T.firstArm) ∧
      Disjoint (walkGraph T.chord) (walkGraph T.secondArm) := by
  have hd := T.edge_disjoint
  rw [T.cycle_graph_split, disjoint_sup_right] at hd
  exact hd

theorem three_paths_cover (T : Theta G) :
    G = walkGraph T.chord ⊔ walkGraph T.firstArm ⊔ walkGraph T.secondArm := by
  conv_lhs => rw [T.cover]
  rw [T.cycle_graph_split, sup_assoc]

theorem three_paths_vertices (T : Theta G) (v : V) :
    v ∈ T.chord.support ∨ v ∈ T.firstArm.support ∨ v ∈ T.secondArm.support := by
  rcases T.vertices v with h | h
  · exact Or.inl h
  · right
    rw [← T.cycle_split, Walk.support_append, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · right
      have hm := List.mem_of_mem_tail h
      simpa using hm

/-- All three paths have positive length; the two cycle arms retain exactly
the original cycle length. -/
theorem path_lengths (T : Theta G) :
    1 ≤ T.chord.length ∧ 1 ≤ T.firstArm.length ∧ 1 ≤ T.secondArm.length ∧
      T.firstArm.length + T.secondArm.length = T.cycle.length ∧ 3 ≤ T.cycle.length := by
  have h1 := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne T.distinct (p := T.firstArm))
  have h2 := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne T.distinct (p := T.secondArm))
  have h3 := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne T.distinct (p := T.chord))
  have hs := congrArg Walk.length T.cycle_split
  simp only [Walk.length_append, Walk.length_reverse] at hs
  exact ⟨h3, h1, h2, hs, T.cycle_isCycle.three_le_length⟩

end Theta

theorem FigureEight.cycle_lengths (F : FigureEight G) :
    3 ≤ F.left.length ∧ 3 ≤ F.right.length :=
  ⟨F.left_cycle.three_le_length, F.right_cycle.three_le_length⟩

theorem Dumbbell.path_lengths (D : Dumbbell G) :
    3 ≤ D.left.length ∧ 3 ≤ D.right.length ∧ 1 ≤ D.bridge.length :=
  ⟨D.left_cycle.three_le_length, D.right_cycle.three_le_length,
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne D.distinct)⟩

end BicyclicCores

/-!
# Counts for the three shapes

The converse check: every witness really describes a graph with exactly one
excess edge. Vertex coverage rules out unmentioned isolated vertices.
-/

namespace BicyclicCores

open SimpleGraph CycleDecomposition
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V}

private theorem disjoint_of_one_common_vertex {a b c d x : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (h : ∀ v, v ∈ p.support → v ∈ q.support → v = x) :
    Disjoint (walkGraph p) (walkGraph q) := by
  apply disjoint_neighborSet.mp
  intro v
  apply Set.disjoint_left.mpr
  intro w hp hq
  have hv := h v (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hp))
    (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert hq))
  have hw := h w (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert
      (show p.toSubgraph.Adj v w from hp).symm))
    (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert
      (show q.toSubgraph.Adj v w from hq).symm))
  exact (walkGraph_le p hp).ne (hv.trans hw.symm)

theorem FigureEight.edge_disjoint (F : FigureEight G) :
    Disjoint (walkGraph F.left) (walkGraph F.right) :=
  disjoint_of_one_common_vertex F.left F.right F.meet

theorem FigureEight.degree_base [Finite V] (F : FigureEight G) :
    (G.neighborSet F.base).ncard = 4 := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet F.base).ncard) F.cover
  rw [degree_sup F.edge_disjoint, cycle_degree F.left_cycle F.left.start_mem_support,
    cycle_degree F.right_cycle F.right.start_mem_support] at he
  exact he

theorem FigureEight.degree_other [Finite V] (F : FigureEight G) (v : V) (hv : v ≠ F.base) :
    (G.neighborSet v).ncard = 2 := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet v).ncard) F.cover
  rw [degree_sup F.edge_disjoint] at he
  rcases F.vertices v with hl | hr
  · have hn : v ∉ F.right.support := fun hr => hv (F.meet v hl hr)
    rw [cycle_degree F.left_cycle hl, walkGraph_degree_zero F.right hn] at he
    exact he
  · have hn : v ∉ F.left.support := fun hl => hv (F.meet v hl hr)
    rw [walkGraph_degree_zero F.left hn, cycle_degree F.right_cycle hr] at he
    exact he

theorem Theta.degree_start [Finite V] (T : Theta G) :
    (G.neighborSet T.start).ncard = 3 := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet T.start).ncard) T.cover
  rw [degree_sup T.edge_disjoint, path_degree_start T.chord_isPath T.distinct,
    cycle_degree T.cycle_isCycle T.cycle.start_mem_support] at he
  exact he

theorem Theta.degree_finish [Finite V] (T : Theta G) :
    (G.neighborSet T.finish).ncard = 3 := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet T.finish).ncard) T.cover
  rw [degree_sup T.edge_disjoint, path_degree_end T.chord_isPath T.distinct,
    cycle_degree T.cycle_isCycle T.finish_mem] at he
  exact he

theorem Theta.degree_other [Finite V] (T : Theta G) (v : V)
    (ha : v ≠ T.start) (hb : v ≠ T.finish) : (G.neighborSet v).ncard = 2 := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet v).ncard) T.cover
  rw [degree_sup T.edge_disjoint] at he
  rcases T.vertices v with hp | hc
  · have hn : v ∉ T.cycle.support := by
      intro hc
      rcases T.meet v hp hc with h | h
      · exact ha h
      · exact hb h
    rw [path_degree_internal T.chord_isPath hp ha hb, walkGraph_degree_zero T.cycle hn] at he
    exact he
  · have hn : v ∉ T.chord.support := by
      intro hp
      rcases T.meet v hp hc with h | h
      · exact ha h
      · exact hb h
    rw [walkGraph_degree_zero T.chord hn, cycle_degree T.cycle_isCycle hc] at he
    exact he

theorem Dumbbell.pieces_edge_disjoint (D : Dumbbell G) :
    Disjoint (walkGraph D.bridge) (walkGraph D.left) ∧
      Disjoint (walkGraph D.bridge ⊔ walkGraph D.left) (walkGraph D.right) := by
  have hpl := disjoint_of_one_common_vertex D.bridge D.left D.left_meet
  have hpr := disjoint_of_one_common_vertex D.bridge D.right D.right_meet
  have hlr := disjoint_of_one_common_vertex (x := D.start) D.left D.right
    (fun v hl hr => False.elim (D.cycles_disjoint v hl hr))
  exact ⟨hpl, disjoint_sup_left.mpr ⟨hpr, hlr⟩⟩

private theorem Dumbbell.degree_sum [Finite V] (D : Dumbbell G) (v : V) :
    (G.neighborSet v).ncard = ((walkGraph D.bridge).neighborSet v).ncard +
      ((walkGraph D.left).neighborSet v).ncard + ((walkGraph D.right).neighborSet v).ncard := by
  have he := congrArg (fun H : SimpleGraph V => (H.neighborSet v).ncard) D.cover
  rwa [degree_sup D.pieces_edge_disjoint.2, degree_sup D.pieces_edge_disjoint.1] at he

theorem Dumbbell.degree_start [Finite V] (D : Dumbbell G) :
    (G.neighborSet D.start).ncard = 3 := by
  rw [D.degree_sum, path_degree_start D.bridge_path D.distinct,
    cycle_degree D.left_cycle D.left.start_mem_support,
    walkGraph_degree_zero D.right (D.cycles_disjoint D.start D.left.start_mem_support)]

theorem Dumbbell.degree_finish [Finite V] (D : Dumbbell G) :
    (G.neighborSet D.finish).ncard = 3 := by
  have hn : D.finish ∉ D.left.support :=
    fun h => D.cycles_disjoint D.finish h D.right.start_mem_support
  rw [D.degree_sum, path_degree_end D.bridge_path D.distinct,
    walkGraph_degree_zero D.left hn, cycle_degree D.right_cycle D.right.start_mem_support]

theorem Dumbbell.degree_other [Finite V] (D : Dumbbell G) (v : V)
    (ha : v ≠ D.start) (hb : v ≠ D.finish) : (G.neighborSet v).ncard = 2 := by
  rw [D.degree_sum]
  rcases D.vertices v with hp | hl | hr
  · have hnl : v ∉ D.left.support := fun hl => ha (D.left_meet v hp hl)
    have hnr : v ∉ D.right.support := fun hr => hb (D.right_meet v hp hr)
    rw [path_degree_internal D.bridge_path hp ha hb,
      walkGraph_degree_zero D.left hnl, walkGraph_degree_zero D.right hnr]
  · have hnp : v ∉ D.bridge.support := fun hp => ha (D.left_meet v hp hl)
    rw [walkGraph_degree_zero D.bridge hnp, cycle_degree D.left_cycle hl,
      walkGraph_degree_zero D.right (D.cycles_disjoint v hl)]
  · have hnp : v ∉ D.bridge.support := fun hp => hb (D.right_meet v hp hr)
    have hnl : v ∉ D.left.support := fun hl => D.cycles_disjoint v hl hr
    rw [walkGraph_degree_zero D.bridge hnp, walkGraph_degree_zero D.left hnl,
      cycle_degree D.right_cycle hr]

private theorem edge_count_of_one_four [Finite V] (a : V)
    (ha : (G.neighborSet a).ncard = 4)
    (hrest : ∀ v, v ≠ a → (G.neighborSet v).ncard = 2) :
    Nat.card G.edgeSet = Nat.card V + 1 := by
  let _ := Fintype.ofFinite V
  classical
  have hdegrees (v : V) : G.degree v = 2 + if v = a then 2 else 0 := by
    rw [← G.ncard_neighborSet]
    by_cases h : v = a
    · subst v; simp [ha]
    · simp [h, hrest v h]
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hdegrees, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, edgeFinset_card] at hs
  simp only [Nat.card_eq_fintype_card]
  omega

private theorem edge_count_of_two_three [Finite V] (a b : V) (hab : a ≠ b)
    (ha : (G.neighborSet a).ncard = 3) (hb : (G.neighborSet b).ncard = 3)
    (hrest : ∀ v, v ≠ a → v ≠ b → (G.neighborSet v).ncard = 2) :
    Nat.card G.edgeSet = Nat.card V + 1 := by
  let _ := Fintype.ofFinite V
  classical
  have hdegrees (v : V) : G.degree v = 2 + (if v = a then 1 else 0) +
      (if v = b then 1 else 0) := by
    rw [← G.ncard_neighborSet]
    by_cases hva : v = a
    · subst v; simp [ha, hab]
    by_cases hvb : v = b
    · subst v; simp [hb, hab.symm]
    · simp [hva, hvb, hrest v hva hvb]
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hdegrees, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, edgeFinset_card] at hs
  simp only [Nat.card_eq_fintype_card]
  omega

theorem FigureEight.edge_count [Finite V] (F : FigureEight G) :
    Nat.card G.edgeSet = Nat.card V + 1 :=
  edge_count_of_one_four F.base F.degree_base F.degree_other

theorem Theta.edge_count [Finite V] (T : Theta G) :
    Nat.card G.edgeSet = Nat.card V + 1 :=
  edge_count_of_two_three T.start T.finish T.distinct T.degree_start T.degree_finish T.degree_other

theorem Dumbbell.edge_count [Finite V] (D : Dumbbell G) :
    Nat.card G.edgeSet = Nat.card V + 1 :=
  edge_count_of_two_three D.start D.finish D.distinct D.degree_start D.degree_finish D.degree_other

private theorem walkGraph_ncard_eq_length {a b : V} {p : G.Walk a b} (hp : p.IsTrail) :
    (walkGraph p).edgeSet.ncard = p.length := by
  have hset : (walkGraph p).edgeSet = p.edgeSet := by
    ext e
    rw [Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph, Walk.mem_edgeSet]
  rw [hset, hp.ncard_edgeSet]

private theorem ncard_edgeSet_sup [Finite V] {H K : SimpleGraph V} (h : Disjoint H K) :
    (H ⊔ K).edgeSet.ncard = H.edgeSet.ncard + K.edgeSet.ncard := by
  rw [edgeSet_sup, Set.ncard_union_eq (disjoint_edgeSet.mpr h)]

/-- The two cycle lengths sum to the order plus one. -/
theorem FigureEight.length_sum [Finite V] (F : FigureEight G) :
    F.left.length + F.right.length = Nat.card V + 1 := by
  calc
    _ = G.edgeSet.ncard := by
      conv_rhs => rw [F.cover]
      rw [ncard_edgeSet_sup F.edge_disjoint, walkGraph_ncard_eq_length F.left_cycle.isTrail,
        walkGraph_ncard_eq_length F.right_cycle.isTrail]
    _ = _ := F.edge_count

/-- The three branch-to-branch path lengths sum to the order plus one. -/
theorem Theta.length_sum [Finite V] (T : Theta G) :
    T.chord.length + T.firstArm.length + T.secondArm.length = Nat.card V + 1 := by
  calc
    _ = G.edgeSet.ncard := by
      conv_rhs => rw [T.cover]
      rw [ncard_edgeSet_sup T.edge_disjoint, walkGraph_ncard_eq_length T.chord_isPath.isTrail,
        walkGraph_ncard_eq_length T.cycle_isCycle.isTrail, ← T.path_lengths.2.2.2.1, add_assoc]
    _ = _ := T.edge_count

/-- The two cycle lengths and the bridge length sum to the order plus one. -/
theorem Dumbbell.length_sum [Finite V] (D : Dumbbell G) :
    D.bridge.length + D.left.length + D.right.length = Nat.card V + 1 := by
  calc
    _ = G.edgeSet.ncard := by
      conv_rhs => rw [D.cover]
      rw [ncard_edgeSet_sup D.pieces_edge_disjoint.2, ncard_edgeSet_sup D.pieces_edge_disjoint.1,
        walkGraph_ncard_eq_length D.bridge_path.isTrail,
        walkGraph_ncard_eq_length D.left_cycle.isTrail,
        walkGraph_ncard_eq_length D.right_cycle.isTrail]
    _ = _ := D.edge_count

end BicyclicCores
