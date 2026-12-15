/-
Copyright (c) 2026 buncho fais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: buncho fais
-/

module

public import LeanPool.BicyclicCores.CoreReduction
import Lean.Elab.Tactic.Omega
public import LeanPool.BicyclicCores.CycleDecomposition

/-!
# Classification of connected bicyclic cores

Degree excess two gives one vertex of degree four or two vertices of degree
three. Decomposing cycles and paths produces three possible shapes.
-/

@[expose] public section

namespace BicyclicCores

open SimpleGraph
open scoped BigOperators

private theorem sum_two_profile {V : Type} [Fintype V] (f : V → ℕ)
    (hs : ∑ v, f v = 2) :
    (∃ a, f a = 2 ∧ ∀ v, v ≠ a → f v = 0) ∨
    (∃ a b, a ≠ b ∧ f a = 1 ∧ f b = 1 ∧ ∀ v, v ≠ a → v ≠ b → f v = 0) := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ v, f v by omega)
  have hsa := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [hs] at hsa
  by_cases htwo : f a = 2
  · left
    refine ⟨a, htwo, fun v hv => ?_⟩
    have hz : ∑ x ∈ Finset.univ.erase a, f x = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hz v (by simp [hv])
  · have ha1 : f a = 1 := by omega
    obtain ⟨b, hbmem, hb⟩ := Finset.sum_pos_iff.mp
      (show 0 < ∑ v ∈ Finset.univ.erase a, f v by omega)
    have hsb := Finset.sum_erase_add (Finset.univ.erase a) f hbmem
    have hba : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hb1 : f b = 1 := by omega
    right
    refine ⟨a, b, hba.symm, ha1, hb1, fun v hva hvb => ?_⟩
    have hz : ∑ x ∈ (Finset.univ.erase a).erase b, f x = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hz v (by simp [hva, hvb])

/-- Exactly one vertex has degree four, or exactly two have degree three.
Every other vertex has degree two. -/
theorem BicyclicCore.degree_profile {V : Type} {G : SimpleGraph V} (C : BicyclicCore G) :
    (∃ a, (C.graph.neighborSet a).ncard = 4 ∧
      ∀ v, v ≠ a → (C.graph.neighborSet v).ncard = 2) ∨
    (∃ a b, a ≠ b ∧ (C.graph.neighborSet a).ncard = 3 ∧
      (C.graph.neighborSet b).ncard = 3 ∧
      ∀ v, v ≠ a → v ≠ b → (C.graph.neighborSet v).ncard = 2) := by
  classical
  let _ : Fintype C.Vertex := Fintype.ofFinite _
  rcases sum_two_profile (fun v => (C.graph.neighborSet v).ncard - 2)
    C.degree_excess_sum with ⟨a, ha, hrest⟩ | ⟨a, b, hab, ha, hb, hrest⟩
  · left
    refine ⟨a, by omega, fun v hv => ?_⟩
    have := hrest v hv
    have := C.min_degree v
    omega
  · right
    refine ⟨a, b, hab, by omega, by omega, fun v hva hvb => ?_⟩
    have := hrest v hva hvb
    have := C.min_degree v
    omega

end BicyclicCores

/-!
# The three bicyclic core shapes

Witnesses are walks in the original graph, with exact intersection and edge-cover
conditions. Their lengths are retained. No suppression of degree-two vertices is used.
-/

namespace BicyclicCores

open SimpleGraph CycleDecomposition

/-- Two simple cycles sharing just their base vertex and covering the graph. -/
structure FigureEight (G : SimpleGraph V) where
  /-- The only vertex common to both cycles. -/
  base : V
  /-- The first cycle, based at the shared vertex. -/
  left : G.Walk base base
  /-- The second cycle, based at the shared vertex. -/
  right : G.Walk base base
  left_cycle : left.IsCycle
  right_cycle : right.IsCycle
  meet : ∀ v, v ∈ left.support → v ∈ right.support → v = base
  cover : G = walkGraph left ⊔ walkGraph right
  vertices : ∀ v, v ∈ left.support ∨ v ∈ right.support

/-- A cycle and a path joining distinct vertices of the cycle, with no other
shared vertices. Splitting the cycle at the second endpoint gives the other
two paths of a theta graph. -/
structure Theta (G : SimpleGraph V) where
  /-- The common initial endpoint of the three paths. -/
  start : V
  /-- The common terminal endpoint of the three paths. -/
  finish : V
  distinct : start ≠ finish
  /-- The cycle whose two arcs give the first two paths. -/
  cycle : G.Walk start start
  cycle_isCycle : cycle.IsCycle
  finish_mem : finish ∈ cycle.support
  /-- The third path, which may have internal vertices off the cycle. -/
  chord : G.Walk start finish
  chord_isPath : chord.IsPath
  meet : ∀ v, v ∈ chord.support → v ∈ cycle.support → v = start ∨ v = finish
  edge_disjoint : Disjoint (walkGraph chord) (walkGraph cycle)
  cover : G = walkGraph chord ⊔ walkGraph cycle
  vertices : ∀ v, v ∈ chord.support ∨ v ∈ cycle.support

/-- Two vertex-disjoint simple cycles and a simple connecting path. The path
meets each cycle only at its own endpoint and the three walks cover every edge. -/
structure Dumbbell (G : SimpleGraph V) where
  /-- The point where the bridge leaves the first cycle. -/
  start : V
  /-- The point where the bridge reaches the second cycle. -/
  finish : V
  distinct : start ≠ finish
  /-- The cycle based at the initial endpoint of the bridge. -/
  left : G.Walk start start
  /-- The cycle based at the terminal endpoint of the bridge. -/
  right : G.Walk finish finish
  /-- The path linking the two disjoint cycles. -/
  bridge : G.Walk start finish
  left_cycle : left.IsCycle
  right_cycle : right.IsCycle
  bridge_path : bridge.IsPath
  cycles_disjoint : ∀ v, v ∈ left.support → v ∉ right.support
  left_meet : ∀ v, v ∈ bridge.support → v ∈ left.support → v = start
  right_meet : ∀ v, v ∈ bridge.support → v ∈ right.support → v = finish
  cover : G = walkGraph bridge ⊔ walkGraph left ⊔ walkGraph right
  vertices : ∀ v, v ∈ bridge.support ∨ v ∈ left.support ∨ v ∈ right.support

namespace CoreClassification

variable {V : Type} [Finite V] {G : SimpleGraph V}

omit [Finite V] in
private theorem disjoint_of_le_sdiff {H K : SimpleGraph V} (hk : K ≤ G \ H) :
    Disjoint H K := by
  apply disjoint_neighborSet.mp
  intro v
  apply Set.disjoint_left.mpr
  intro w hH hK
  exact (hk hK).2 hH

private theorem degree_mono {H K : SimpleGraph V} (hle : H ≤ K) (v : V) :
    (H.neighborSet v).ncard ≤ (K.neighborSet v).ncard :=
  Set.ncard_le_ncard (neighborSet_mono hle v)

private theorem two_le_degree_sup_of_pos {H K : SimpleGraph V} {v : V}
    (disjoint : Disjoint H K)
    (left : 0 < (H.neighborSet v).ncard → 2 ≤ (H.neighborSet v).ncard)
    (right : 0 < (K.neighborSet v).ncard → 2 ≤ (K.neighborSet v).ncard)
    (positive : 0 < ((H ⊔ K).neighborSet v).ncard) :
    2 ≤ ((H ⊔ K).neighborSet v).ncard := by
  rw [degree_sup disjoint] at positive ⊢
  by_cases leftPositive : 0 < (H.neighborSet v).ncard
  · have := left leftPositive
    omega
  · have := right (by omega)
    omega

omit [Finite V] in
private theorem two_le_walk_degree_of_pos {a b v : V} (p : G.Walk a b)
    (nonempty : ¬ p.Nil)
    (degree : v ∈ p.support → ((walkGraph p).neighborSet v).ncard = 2)
    (positive : 0 < ((walkGraph p).neighborSet v).ncard) :
    2 ≤ ((walkGraph p).neighborSet v).ncard :=
  (degree ((walkGraph_degree_pos_iff nonempty).mp positive)).ge

/-- The single degree-four vertex is the meeting point of two cycles. -/
theorem figureEight_of_degree_four (hconn : G.Connected) (a : V)
    (ha : (G.neighborSet a).ncard = 4)
    (hrest : ∀ v, v ≠ a → (G.neighborSet v).ncard = 2)
    (hex : ∃ u, ∃ p : G.Walk u u, p.IsCycle) : Nonempty (FigureEight G) := by
  classical
  obtain ⟨u, c, hc⟩ := hex
  have hac : a ∈ c.support := by
    by_contra hn
    apply hn
    exact cycle_contains_reachable hc
      (fun v hv => (hrest v (fun h => hn (h ▸ hv))).le) (hconn u a)
  let p := c.rotate a hac
  have hp : p.IsCycle := hc.rotate hac
  let R := G \ walkGraph p
  have hR (v : V) : (R.neighborSet v).ncard =
      (G.neighborSet v).ncard - ((walkGraph p).neighborSet v).ncard :=
    degree_sdiff (walkGraph_le p) v
  have hRa : (R.neighborSet a).ncard = 2 := by
    rw [hR, ha, cycle_degree hp p.start_mem_support]
  have hRdeg (v : V) : (R.neighborSet v).ncard = 0 ∨ (R.neighborSet v).ncard = 2 := by
    by_cases hv : v = a
    · subst v; exact Or.inr hRa
    rw [hR, hrest v hv]
    by_cases hmem : v ∈ p.support
    · rw [cycle_degree hp hmem]; exact Or.inl rfl
    · rw [walkGraph_degree_zero p hmem]; exact Or.inr rfl
  obtain ⟨q, hq, hqR⟩ := exists_cycle_in (show R ≤ G from sdiff_le) hRdeg a hRa
  have hd : Disjoint (walkGraph p) (walkGraph q) := disjoint_of_le_sdiff hqR
  have hmeet (v : V) (hvp : v ∈ p.support) (hvq : v ∈ q.support) : v = a := by
    by_contra hva
    have hle := degree_mono hqR v
    rw [cycle_degree hq hvq, hR, hrest v hva, cycle_degree hp hvp] at hle
    omega
  have hcover : G = walkGraph p ⊔ walkGraph q := by
    apply eq_of_saturated hconn (sup_le (walkGraph_le p) (walkGraph_le q)) a
    · rw [degree_sup hd, cycle_degree hp p.start_mem_support,
        cycle_degree hq q.start_mem_support]
      omega
    · intro v hpos
      by_cases hva : v = a
      · subst v
        rw [ha, degree_sup hd, cycle_degree hp p.start_mem_support,
          cycle_degree hq q.start_mem_support]
      rw [hrest v hva]
      exact two_le_degree_sup_of_pos hd (two_le_walk_degree_of_pos p hp.not_nil (cycle_degree hp))
        (two_le_walk_degree_of_pos q hq.not_nil (cycle_degree hq)) hpos
  refine ⟨⟨a, p, q, hp, hq, hmeet, hcover, fun v => vertices_of_cover_two p q hcover ?_⟩⟩
  by_cases hva : v = a
  · subst v; rw [ha]; omega
  · rw [hrest v hva]; omega

/-- Joining the two degree-three vertices leaves either one cycle or two. -/
theorem theta_or_dumbbell_of_degree_three (hconn : G.Connected) (a b : V)
    (hab : a ≠ b) (ha : (G.neighborSet a).ncard = 3)
    (hb : (G.neighborSet b).ncard = 3)
    (hrest : ∀ v, v ≠ a → v ≠ b → (G.neighborSet v).ncard = 2) :
    Nonempty (Theta G) ∨ Nonempty (Dumbbell G) := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_isPath a b
  let R := G \ walkGraph p
  have hRG : R ≤ G := sdiff_le
  have hR (v : V) : (R.neighborSet v).ncard =
      (G.neighborSet v).ncard - ((walkGraph p).neighborSet v).ncard :=
    degree_sdiff (walkGraph_le p) v
  have hRa : (R.neighborSet a).ncard = 2 := by
    rw [hR, ha, path_degree_start hp hab]
  have hRb : (R.neighborSet b).ncard = 2 := by
    rw [hR, hb, path_degree_end hp hab]
  have hRinternal (v : V) (hvp : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
      (R.neighborSet v).ncard = 0 := by
    rw [hR, hrest v hva hvb, path_degree_internal hp hvp hva hvb]
  have hRdeg (v : V) : (R.neighborSet v).ncard = 0 ∨ (R.neighborSet v).ncard = 2 := by
    by_cases hva : v = a
    · subst v; exact Or.inr hRa
    by_cases hvb : v = b
    · subst v; exact Or.inr hRb
    by_cases hvp : v ∈ p.support
    · exact Or.inl (hRinternal v hvp hva hvb)
    · right
      rw [hR, hrest v hva hvb, walkGraph_degree_zero p hvp]
  have hRle (v : V) : (R.neighborSet v).ncard ≤ 2 := by
    rcases hRdeg v with h | h <;> omega
  obtain ⟨cR, hcR⟩ := exists_cycle_at_of_zero_or_two hRdeg a hRa
  let c := cR.mapLe hRG
  have hc : c.IsCycle := hcR.mapLe hRG
  have hc_le : walkGraph c ≤ R := by rw [walkGraph_mapLe]; exact walkGraph_le cR
  have hpc : Disjoint (walkGraph p) (walkGraph c) := disjoint_of_le_sdiff hc_le
  have hinter {u : V} (q : G.Walk u u) (hq : q.IsCycle) (hql : walkGraph q ≤ R)
      (v : V) (hvp : v ∈ p.support) (hvq : v ∈ q.support) : v = a ∨ v = b := by
    by_contra hn
    have hva : v ≠ a := fun h => hn (Or.inl h)
    have hvb : v ≠ b := fun h => hn (Or.inr h)
    have hle := degree_mono hql v
    rw [cycle_degree hq hvq, hRinternal v hvp hva hvb] at hle
    omega
  by_cases hbc : b ∈ c.support
  · left
    have hcover : G = walkGraph p ⊔ walkGraph c := by
      apply eq_of_saturated hconn (sup_le (walkGraph_le p) (walkGraph_le c)) a
      · rw [degree_sup hpc, path_degree_start hp hab, cycle_degree hc c.start_mem_support]
        omega
      · intro v hpos
        by_cases hva : v = a
        · subst v
          rw [ha, degree_sup hpc, path_degree_start hp hab, cycle_degree hc c.start_mem_support]
        by_cases hvb : v = b
        · subst v
          rw [hb, degree_sup hpc, path_degree_end hp hab, cycle_degree hc hbc]
        rw [hrest v hva hvb]
        exact two_le_degree_sup_of_pos hpc
          (two_le_walk_degree_of_pos p (Walk.not_nil_of_ne hab)
            (fun hv => path_degree_internal hp hv hva hvb))
          (two_le_walk_degree_of_pos c hc.not_nil (cycle_degree hc)) hpos
    refine ⟨⟨a, b, hab, c, hc, hbc, p, hp, hinter c hc hc_le, hpc, hcover,
      fun v => vertices_of_cover_two p c hcover ?_⟩⟩
    by_cases hva : v = a
    · subst v; rw [ha]; omega
    by_cases hvb : v = b
    · subst v; rw [hb]; omega
    · rw [hrest v hva hvb]; omega
  · right
    obtain ⟨dR, hdR⟩ := exists_cycle_at_of_zero_or_two hRdeg b hRb
    let d := dR.mapLe hRG
    have hd : d.IsCycle := hdR.mapLe hRG
    have hd_le : walkGraph d ≤ R := by rw [walkGraph_mapLe]; exact walkGraph_le dR
    have hpd : Disjoint (walkGraph p) (walkGraph d) := disjoint_of_le_sdiff hd_le
    have hcd (v : V) (hvc : v ∈ c.support) (hvd : v ∈ d.support) : False := by
      have hvcR : v ∈ cR.support := by simpa only [c, Walk.support_mapLe_eq_support] using hvc
      have hvdR : v ∈ dR.support := by simpa only [d, Walk.support_mapLe_eq_support] using hvd
      have habR : R.Reachable a b :=
        (cR.reachable_of_mem_support cR.start_mem_support hvcR).trans
          (dR.reachable_of_mem_support hvdR dR.start_mem_support)
      have hbcR := cycle_contains_reachable hcR (fun v _ => hRle v) habR
      exact hbc (by simpa only [c, Walk.support_mapLe_eq_support] using hbcR)
    have hcdE : Disjoint (walkGraph c) (walkGraph d) := by
      apply disjoint_neighborSet.mp
      intro v
      apply Set.disjoint_left.mpr
      intro w hcw hdw
      exact hcd v (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hcw))
        (d.mem_verts_toSubgraph.mp (d.toSubgraph.edge_vert hdw))
    have hpcd : Disjoint (walkGraph p ⊔ walkGraph c) (walkGraph d) :=
      disjoint_sup_left.mpr ⟨hpd, hcdE⟩
    have hleft (v : V) (hvp : v ∈ p.support) (hvc : v ∈ c.support) : v = a := by
      rcases hinter c hc hc_le v hvp hvc with h | h
      · exact h
      · exact False.elim (hbc (h ▸ hvc))
    have hright (v : V) (hvp : v ∈ p.support) (hvd : v ∈ d.support) : v = b := by
      rcases hinter d hd hd_le v hvp hvd with h | h
      · exact False.elim (hcd a c.start_mem_support (h ▸ hvd))
      · exact h
    have hcover : G = walkGraph p ⊔ walkGraph c ⊔ walkGraph d := by
      apply eq_of_saturated hconn
        (sup_le (sup_le (walkGraph_le p) (walkGraph_le c)) (walkGraph_le d)) a
      · rw [degree_sup hpcd, degree_sup hpc, path_degree_start hp hab,
          cycle_degree hc c.start_mem_support]
        omega
      · intro v hpos
        by_cases hva : v = a
        · subst v
          rw [ha, degree_sup hpcd, degree_sup hpc, path_degree_start hp hab,
            cycle_degree hc c.start_mem_support]
          omega
        by_cases hvb : v = b
        · subst v
          rw [hb, degree_sup hpcd, degree_sup hpc, path_degree_end hp hab,
            cycle_degree hd d.start_mem_support]
          omega
        rw [hrest v hva hvb]
        exact two_le_degree_sup_of_pos hpcd
          (two_le_degree_sup_of_pos hpc
            (two_le_walk_degree_of_pos p (Walk.not_nil_of_ne hab)
              (fun hv => path_degree_internal hp hv hva hvb))
            (two_le_walk_degree_of_pos c hc.not_nil (cycle_degree hc)))
          (two_le_walk_degree_of_pos d hd.not_nil (cycle_degree hd)) hpos
    refine ⟨⟨a, b, hab, c, d, p, hc, hd, hp, hcd, hleft, hright, hcover,
      fun v => vertices_of_cover_three p c d hcover ?_⟩⟩
    by_cases hva : v = a
    · subst v; rw [ha]; omega
    by_cases hvb : v = b
    · subst v; rw [hb]; omega
    · rw [hrest v hva hvb]; omega

end CoreClassification

/-- Every extracted bicyclic core belongs to one of the three families, with
the full original paths, their lengths, and all their edges retained. -/
theorem BicyclicCore.classify {V : Type} {G : SimpleGraph V} (C : BicyclicCore G) :
    Nonempty (FigureEight C.graph) ∨ Nonempty (Theta C.graph) ∨ Nonempty (Dumbbell C.graph) := by
  rcases C.degree_profile with ⟨a, ha, hrest⟩ | ⟨a, b, hab, ha, hb, hrest⟩
  · left
    have _ : Nonempty C.Vertex := C.connected.nonempty
    apply CoreClassification.figureEight_of_degree_four C.connected a ha hrest
    apply C.graph.exists_isCycle_of_card_le
    change Nat.card C.Vertex ≤ Nat.card C.graph.edgeSet
    rw [C.edge_count]
    omega
  · exact Or.inr (CoreClassification.theta_or_dumbbell_of_degree_three
      C.connected a b hab ha hb hrest)

end BicyclicCores
