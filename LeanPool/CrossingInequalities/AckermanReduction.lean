/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We isolate triples by deletion and retain all their contacts. -/

public import LeanPool.CrossingInequalities.AckermanTriangleFree
public import LeanPool.CrossingInequalities.Preliminaries.KPlanarDrawing

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card.Arithmetic
import LeanPool.CrossingInequalities.PlanarizationDigon
import LeanPool.CrossingInequalities.PlanarizationDrawing

/-!
# Isolating triples of mutually crossing edges

Consider the crossing graph of a drawing with at most four crossings on each edge. Each
vertex of a triangle in the crossing graph has at most two neighbors outside it. Thus we
can isolate a triple of mutually crossing edges by deleting at most six other edges of the
drawing. We charge the isolated triple for all six deletions at once. The rest of the
argument only has to treat ordinary edges in a triangle-free crossing graph.

Tangencies and repeated intersections are allowed. We first select the triples by edge
deletion, then form a planarization counting only vertices in the support of the graph.
We smooth only the ordinary strands. This keeps all six ends of each selected triple
in one component when the original vertices are split.

## References

* A. Büngener, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3), Proposition 7.
  Here the cost of the deleted edges replaces the geometric hexagon construction.
* C. Folkerts, *Indecomposable generalized permutahedra*, Lean development
  `graphical_zonotopes`. The external neighbor estimate uses the same partition
  of the neighborhood as `GraphicalZonotopes.clique_degree_lower`.
-/

public section

namespace SimpleGraph

/-! ### Selecting the isolated triples -/

variable {V : Type*} {G H : SimpleGraph V} {X : SimpleGraph (Sym2 V)}
  {T : Finset (Finset (Sym2 V))} {t : Finset (Sym2 V)}

/-- In the crossing graph `X`, the edges `t` form an isolated triangle after restriction to `H`. -/
private structure IsolatedTriple (H : SimpleGraph V) (X : SimpleGraph (Sym2 V))
    (t : Finset (Sym2 V)) : Prop where
  subset : (t : Set (Sym2 V)) ⊆ H.edgeSet
  triangle : X.IsNClique 3 t
  closed : ∀ ⦃e f⦄, e ∈ t → f ∈ H.edgeSet → X.Adj e f → f ∈ t

namespace IsolatedTriple

private theorem eq_of_mem {u : Finset (Sym2 V)} (ht : H.IsolatedTriple X t)
    (hu : H.IsolatedTriple X u) {e : Sym2 V} (het : e ∈ t) (heu : e ∈ u) : t = u := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [ht.triangle.card_eq, hu.triangle.card_eq])
  intro f hf
  by_cases hef : e = f
  · exact hef ▸ heu
  · exact hu.closed heu (ht.subset hf) (ht.triangle.isClique het hf hef)

private theorem restrict (ht : H.IsolatedTriple X t) {K : SimpleGraph V}
    (hle : K ≤ H) (h : (t : Set (Sym2 V)) ⊆ K.edgeSet) : K.IsolatedTriple X t :=
  ⟨h, ht.triangle, fun _ _ he hf ↦ ht.closed he (edgeSet_mono hle hf)⟩

variable [Finite V]

/-- A vertex of a clique has all the other clique vertices as neighbors. -/
private lemma clique_neighbor_count {W : Type*} [Finite W] {G : SimpleGraph W}
    {C : Finset W} (hC : G.IsClique C) {v : W} (hv : v ∈ C) :
    C.card - 1 + (G.neighborSet v \ (C : Set W)).ncard = (G.neighborSet v).ncard := by
  have he : G.neighborSet v ∩ (C : Set W) = (C : Set W) \ {v} := by
    ext w
    change G.Adj v w ∧ w ∈ C ↔ w ∈ C ∧ w ≠ v
    exact ⟨fun h ↦ ⟨h.2, h.1.ne'⟩, fun h ↦ ⟨hC hv h.1 (Ne.symm h.2), h.1⟩⟩
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet v) (C : Set W), he,
    Set.ncard_sdiff_singleton_of_mem (show v ∈ (C : Set W) from hv), Set.ncard_coe_finset]

/-- At most six edges outside a crossing triangle meet one of its members. -/
private theorem external_neighbors (ht : X.IsNClique 3 t)
    (hdeg : ∀ e ∈ t, (X.neighborSet e).ncard ≤ 4) :
    {f | f ∉ t ∧ ∃ e ∈ t, X.Adj e f}.ncard ≤ 6 := by
  let N (e : Sym2 V) := X.neighborSet e \ (t : Set (Sym2 V))
  have hN (e) (he : e ∈ t) : (N e).ncard ≤ 2 := by
    have hc := (clique_neighbor_count ht.isClique he).le.trans (hdeg e he)
    rw [ht.card_eq] at hc
    exact Nat.le_of_add_le_add_left hc
  have hsub : {f | f ∉ t ∧ ∃ e ∈ t, X.Adj e f} ⊆ ⋃ e ∈ t, N e := by
    rintro f ⟨hf, e, he, hef⟩
    exact Set.mem_iUnion₂.mpr ⟨e, he, hef, hf⟩
  refine (Set.ncard_le_ncard hsub).trans ((t.set_ncard_biUnion_le N).trans
    ((Finset.sum_le_sum hN).trans ?_))
  rw [Finset.sum_const, smul_eq_mul, ht.card_eq]

/-- We count each isolated triple with weight nine, leaving a budget for six deletions. -/
private structure Heavy (G : SimpleGraph V) (X : SimpleGraph (Sym2 V))
    (T : Finset (Finset (Sym2 V))) (H : SimpleGraph V) : Prop where
  le : H ≤ G
  isolated : ∀ t ∈ T, H.IsolatedTriple X t
  bound : 6 * max 3 H.support.ncard < H.edgeSet.ncard + 6 * T.card + 12

private theorem Heavy.add_triangle (h : Heavy G X T H)
    (hdeg : ∀ e ∈ G.edgeSet, (X.neighborSet e).ncard ≤ 4)
    (ht : X.IsNClique 3 t) (hsub : (t : Set (Sym2 V)) ⊆ H.edgeSet)
    (hnew : ∀ a ∈ t, ∀ u ∈ T, a ∉ u) :
    ∃ U, T.card < U.card ∧ ∃ K, Heavy G X U K := by
  classical
  let S := {f | f ∉ t ∧ ∃ e ∈ t, X.Adj e f}
  let K := H.deleteEdges S
  have hK : K.edgeSet = H.edgeSet \ S := edgeSet_deleteEdges _
  have hKH : K ≤ H := H.deleteEdges_le S
  obtain ⟨hHG, hT, hbound⟩ := h
  have htn : t ∉ T := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < t.card by rw [ht.card_eq]; decide)
    exact fun hmem ↦ hnew a ha t hmem ha
  refine ⟨insert t T, by rw [Finset.card_insert_of_notMem htn]; omega, K, hKH.trans hHG, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨?_, ht, ?_⟩
      · intro e he
        rw [hK]
        exact ⟨hsub he, fun h ↦ h.1 he⟩
      · intro e f he hf hef
        rw [hK] at hf
        exact by_contra fun hft ↦ hf.2 ⟨hft, e, he, hef⟩
    · refine (hT u hu).restrict hKH ?_
      intro f hf
      rw [hK]
      refine ⟨(hT u hu).subset hf, ?_⟩
      rintro ⟨-, e, he, hef⟩
      exact hnew e he u hu ((hT u hu).closed hf (hsub he) hef.symm)
  · have hsize : S.ncard ≤ 6 := external_neighbors ht fun e he ↦ hdeg e (edgeSet_mono hHG (hsub he))
    have hcard : H.edgeSet.ncard ≤ K.edgeSet.ncard + S.ncard := by
      rw [hK]
      exact Set.ncard_le_ncard_sdiff_add_ncard _ _
    have hmon := Set.ncard_le_ncard (support_mono hKH)
    rw [Finset.card_insert_of_notMem htn]
    omega

private theorem support_three_of_two_edges (he : 2 ≤ H.edgeSet.ncard) : 3 ≤ H.support.ncard := by
  classical
  let := Fintype.ofFinite V
  by_contra! hsmall
  have hb : H.edgeSet.ncard ≤ H.support.ncard.choose 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← card_edgeFinset_induce_support,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact card_edgeFinset_le_card_choose_two
  have hc := hb.trans (Nat.choose_le_choose 2 (show H.support.ncard ≤ 2 by omega))
  exact Nat.not_succ_le_self 1 (he.trans hc)

private theorem Heavy.three_edges (h : Heavy G X T H) : 3 ≤ H.edgeSet.ncard := by
  rcases T.eq_empty_or_nonempty with hempty | ⟨t, ht⟩
  · have := h.bound
    rw [hempty, Finset.card_empty] at this
    omega
  · have he := Set.ncard_le_ncard (h.isolated t ht).subset
    rwa [Set.ncard_coe_finset, (h.isolated t ht).triangle.card_eq] at he

private theorem Heavy.delete_leaf (h : Heavy G X T H) {u v : V} (he : H.Adj u v)
    (hnew : ∀ t ∈ T, s(u, v) ∉ t) (huniq : ∀ w, H.Adj u w → w = v) :
    ∃ K, Heavy G X T K ∧ K.edgeSet.ncard < H.edgeSet.ncard := by
  let K := H.deleteEdges {s(u, v)}
  have hK : K.edgeSet = H.edgeSet \ {s(u, v)} := edgeSet_deleteEdges _
  have hKH : K ≤ H := H.deleteEdges_le _
  have hs : K.support.ncard < H.support.ncard := by
    refine Set.ncard_lt_ncard ?_
    refine (Set.ssubset_iff_of_subset (support_mono hKH)).mpr ⟨u, ⟨v, he⟩, ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hw
    exact hnot (congrArg (fun x ↦ s(u, x)) (huniq w hadj))
  have hc : K.edgeSet.ncard + 1 = H.edgeSet.ncard := by
    rw [hK]
    exact Set.ncard_sdiff_singleton_add_one he
  refine ⟨K, ⟨hKH.trans h.le, ?_, ?_⟩, by omega⟩
  · intro t ht
    refine (h.isolated t ht).restrict hKH ?_
    intro e he
    rw [hK]
    refine ⟨(h.isolated t ht).subset he, ?_⟩
    rintro (rfl : e = s(u, v))
    exact hnew t ht he
  · have hn := h.three_edges
    have hb := h.bound
    rw [max_eq_right (support_three_of_two_edges (H := K) (by omega))]
    omega

end IsolatedTriple

/-- A reduced counterexample to the four-planar density bound. Its isolated triples have
weight nine each. Every other edge has weight one and has no end of degree one. -/
private structure TripleReduction (H : SimpleGraph V) (X : SimpleGraph (Sym2 V))
    (T : Finset (Finset (Sym2 V))) : Prop where
  size : 3 ≤ H.support.ncard
  heavy : 6 * H.support.ncard < H.edgeSet.ncard + 6 * T.card + 12
  isolated : ∀ t ∈ T, H.IsolatedTriple X t
  covered : ∀ ⦃a b c⦄, a ∈ H.edgeSet → b ∈ H.edgeSet → c ∈ H.edgeSet →
    X.Adj a b → X.Adj a c → X.Adj b c → ∃ t ∈ T, a ∈ t
  noLeaf : ∀ ⦃u v⦄, H.Adj u v → (∀ t ∈ T, s(u, v) ∉ t) → ∃ w, H.Adj u w ∧ w ≠ v

open IsolatedTriple in
/-- If the density bound fails, it still fails after isolating triangles and pruning
ordinary leaves. No rerouting of the drawing is needed. -/
private theorem exists_tripleReduction [Finite V] (hV : 3 ≤ Nat.card V)
    (hm : 6 * Nat.card V < G.edgeSet.ncard + 12)
    (hdeg : ∀ e ∈ G.edgeSet, (X.neighborSet e).ncard ≤ 4) :
    ∃ H ≤ G, ∃ T, H.TripleReduction X T := by
  classical
  let := Fintype.ofFinite V
  let A := {T | ∃ H, Heavy G X T H}
  have hA : A.Nonempty := by
    have hn := Set.ncard_le_ncard (Set.subset_univ G.support)
    rw [Set.ncard_univ] at hn
    refine ⟨∅, G, le_rfl, ?_, ?_⟩
    · simp
    · rw [Finset.card_empty]
      omega
  obtain ⟨T, hT, hmax⟩ := Set.exists_max_image A Finset.card (Set.toFinite _) hA
  obtain ⟨H, hH, hmin⟩ := Set.exists_min_image {H | Heavy G X T H}
    (fun H ↦ H.edgeSet.ncard) (Set.toFinite _) hT
  have h : Heavy G X T H := hH
  have hs := support_three_of_two_edges ((by decide : 2 ≤ 3).trans h.three_edges)
  refine ⟨H, h.le, T, hs, ?_, h.isolated, ?_, ?_⟩
  · simpa only [max_eq_right hs] using h.bound
  · intro a b c ha hb hc hab hac hbc
    by_contra! hnew
    have ht : X.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
    have hs : (↑({a, b, c} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ H.edgeSet := by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff, ha, hb, hc, and_self]
    obtain ⟨U, hlt, hU⟩ := h.add_triangle hdeg ht hs fun e he t hmem het ↦ by
      apply hnew t hmem
      by_cases hea : e = a
      · exact hea ▸ het
      · exact (h.isolated t hmem).closed het ha (ht.isClique he (by simp) hea)
    exact hlt.not_ge (hmax U hU)
  · intro u v huv hnew
    by_contra! huniq
    obtain ⟨K, hK, hlt⟩ := h.delete_leaf huv hnew huniq
    exact hlt.not_ge (hmin K hK)

end SimpleGraph

/-! ### Restricting the drawing and passing to a map -/

open Function

namespace SimpleGraph

universe u

open PaperLib.SimpleGraph PaperLib.SimpleGraph.Planarization

namespace TripleReduction

variable {V : Type u} {G H : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- In the crossing graph we forget how often a given pair meets. -/
private def crossingGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : SimpleGraph (Sym2 V) where
  Adj e f := G.EdgePairCrosses ν γ s(e, f)
  symm := ⟨fun e f h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := by
    constructor
    rintro e ⟨u, v, x, y, _, _, he, hne, -⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;> exact hne (h₁.symm.trans h₂)

private theorem degree_le [Finite V] (hD : G.IsSimpleDrawing ν γ) (e : Sym2 V) :
    ((crossingGraph G ν γ).neighborSet e).ncard ≤ G.edgeCrossingCount ν γ e := by
  let f : Sym2 V → Sym2 (Sym2 V) := fun a ↦ s(e, a)
  have hi : Injective f := fun _ _ hab ↦ Sym2.congr_right.mp hab
  have hf := hD.finite_edgeCrossingIncidences e
  rw [← Set.ncard_image_of_injective _ hi, edgeCrossingCount_def]
  refine (Set.ncard_le_ncard ?_ (hf.image Prod.fst)).trans (Set.ncard_image_le hf)
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨u, v, x, y, huv, hxy, hp, hn, z, hz⟩ := hb
  exact ⟨(s(e, b), z), ⟨⟨u, v, x, y, huv, hxy, hp, hn, hz⟩, Sym2.mem_mk_left _ _⟩, rfl⟩

variable {D : Type u} {P : Planarization V D}
  {T : Finset (Finset (Sym2 V))} {hle : H ≤ G} {X : SimpleGraph (Sym2 V)}

private abbrev groups (T : Finset (Finset (Sym2 V))) (t : T) : Set (Sym2 V) := t.val

/-- Deleting other edges leaves the contacts of each surviving pair unchanged. -/
private theorem crosses_iff
    (hP : P.Realizes H ν (fun _ _ h ↦ γ (hle h))) (e f : Sym2 V) :
    P.Crosses e f ↔ e ∈ H.edgeSet ∧ f ∈ H.edgeSet ∧ (crossingGraph G ν γ).Adj e f := by
  rw [hP.crosses_iff]
  constructor
  · rintro ⟨a, b, x, y, hab, hxy, hp, hn, hz⟩
    refine ⟨?_, ?_, a, b, x, y, hle hab, hle hxy, hp, hn, hz⟩ <;>
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rintro ⟨he, hf, a, b, x, y, hab, hxy, hp, hn, hz⟩
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, x, y, he, hf, hp, hn, hz⟩
    · exact ⟨a, b, x, y, hf, he, hp, hn, hz⟩

private theorem saturated (h : H.TripleReduction X T) {e f : Sym2 V} (i : T)
    (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (hadj : X.Adj e f) :
    e ∈ groups T i ↔ f ∈ groups T i := by
  have ht := h.isolated i.val i.property
  exact ⟨fun hm ↦ ht.closed hm hf hadj, fun hm ↦ ht.closed hm he hadj.symm⟩

private theorem no_leaves (h : H.TripleReduction X T)
    (hP : P.Realizes H ν (fun _ _ e ↦ γ (hle e)))
    (d : D) (ho : P.Original d) (hu : ¬ InTriple (groups T) (P.edge d)) :
    P.rot d ≠ d := by
  obtain ⟨w, hw, hne⟩ := h.noLeaf (hP.adj d) fun t ht hm ↦ hu ⟨⟨t, ht⟩, hm⟩
  exact hP.rot_ne_of_adj ho hw hne

private theorem six_ends [Finite V] (h : H.TripleReduction X T)
    (hsrc : ∀ a b, H.Adj a b → ∃ d, P.Original d ∧ P.tail d = a ∧ P.tail (P.rev d) = b)
    (i : T) : Nat.card {d // P.edge d ∈ i.val ∧ P.Original d} = 6 := by
  have hi := h.isolated i.val i.property
  change Nat.card {d // P.edge d ∈ (i.val : Set (Sym2 V)) ∧ P.Original d} = 6
  rw [P.card_original_on hsrc hi.subset, Set.ncard_coe_finset, hi.triangle.card_eq]

variable {D' : Type u} {Q : Planarization V D'}

private theorem isolated_after_reduction [Finite V] (hD : G.IsGoodDrawing ν γ)
    (ht : H.TripleReduction (crossingGraph G ν γ) T)
    (hP : P.Realizes H ν (fun _ _ e ↦ γ (hle e)))
    (hQ : P.IsReduction Q (InTriple (groups T))) :
    Q.IsolatedTriples (groups T) := by
  have hc := crosses_iff hP
  refine ⟨?_, ?_, ?_, ?_, ht.six_ends (fun a b he ↦ ?_)⟩
  · intro i j e hei hej
    exact Subtype.ext ((ht.isolated _ i.property).eq_of_mem (ht.isolated _ j.property) hei hej)
  · intro i e f he hf hne
    have hu := ht.isolated _ i.property
    exact hQ.marked ⟨i, he⟩ ((hc _ _).mpr ⟨hu.subset he, hu.subset hf,
      hu.triangle.isClique he hf hne⟩)
  · intro i d hd
    by_cases he : Q.edge d = Q.edge (Q.rot d)
    · rw [he]
    have hx : Q.Crosses (Q.edge d) (Q.edge (Q.rot d)) :=
      ⟨d, Q.rot d, hQ.full _ hd, Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.SameCycle.refl _ _), rfl, rfl, he⟩
    obtain ⟨hu, hv, huv⟩ := (hc _ _).mp (hQ.crosses hx)
    exact (ht.saturated i hu hv huv).symm
  · intro i d e hd he od oe hde
    have hlabels : Q.edge d = Q.edge e := by
      by_contra hn
      have hcross := (ht.isolated _ i.property).triangle.isClique hd he hn
      exact hD.disjoint_of_edgePairCrosses hcross (Q.tail e)
        ⟨hde ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    refine Q.simple _ _ od oe hde ?_
    rwa [Planarization.edge, Planarization.edge, hde, Sym2.congr_right] at hlabels
  · exact (hQ.original a b).mpr (hP.exists_original a b he)

private theorem ordinary_after_reduction
    (ht : H.TripleReduction (crossingGraph G ν γ) T)
    (hP : P.Realizes H ν (fun _ _ e ↦ γ (hle e)))
    (hK : H.IsKPlanarDrawing 4 ν (fun _ _ e ↦ γ (hle e)))
    (hQ : P.IsReduction Q (InTriple (groups T)))
    (hT : Q.IsolatedTriples (groups T)) :
    Q.TriangleFreeOutside (InTriple (groups T)) := by
  refine ⟨hQ.full, fun d hd ↦ exists_congr fun i ↦ hT.closed i d hd, hQ.opposite,
    hQ.face, ?_, ?_⟩
  · exact hQ.depth (k := fun _ ↦ 4) fun d ↦
      (hP.depth_le d).trans ((isKPlanarDrawing_iff.mp hK).right _ (hP.adj d))
  · intro a b c ha hab hac hbc
    have hc := crosses_iff hP
    obtain ⟨ha', hb', hab'⟩ := (hc _ _).mp (hQ.crosses hab)
    obtain ⟨-, hc', hac'⟩ := (hc _ _).mp (hQ.crosses hac)
    obtain ⟨-, -, hbc'⟩ := (hc _ _).mp (hQ.crosses hbc)
    obtain ⟨t, htT, hat⟩ := ht.covered ha' hb' hc' hab' hac' hbc'
    exact ha ⟨⟨t, htT⟩, hat⟩

end TripleReduction

open TripleReduction in
/-- A counterexample yields a planarization in which all ordinary contacts are transverse,
and every crossing triangle lies in a selected component with six distinct ends. The
`12` darts charged to each component account for the at most six discarded edges. -/
theorem IsKPlanar.exists_heavy_triangleFreeOutside {V : Type u} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsKPlanar 4) (hn : 3 ≤ Nat.card V) (hm : 6 * Nat.card V < G.edgeSet.ncard + 12) :
    ∃ (D ι : Type u) (_ : Finite D) (_ : Finite ι) (Q : Planarization V D)
      (T : ι → Set (Sym2 V)) (n : ℕ), Q.HasEulerBound n ∧ Q.IsolatedTriples T ∧
        Q.TriangleFreeOutside (InTriple T) ∧
          12 * n < Nat.card {d // Q.Original d} + 12 * Nat.card ι + 24 := by
  obtain ⟨ν, γ, hD⟩ := isKPlanar_iff.mp h4
  obtain ⟨hs, hk⟩ := isKPlanarDrawing_iff.mp hD
  obtain ⟨H, hle, T, ht⟩ := exists_tripleReduction (X := crossingGraph G ν γ) hn hm
    (fun e he ↦ (degree_le hs e).trans (hk e he))
  have hK := hD.mono hle
  obtain ⟨D, _, P, hP⟩ := (isKPlanarDrawing_iff.mp hK).left.exists_planarization ht.size
  have hmark : ∀ e f, P.Crosses e f →
      (InTriple (groups T) e ↔ InTriple (groups T) f) := by
    intro e f hef
    obtain ⟨he, hf, hx⟩ := (crosses_iff hP e f).mp hef
    exact exists_congr fun i ↦ ht.saturated i he hf hx
  obtain ⟨D', _, Q, hQ⟩ := P.exists_reduction _ hmark (ht.no_leaves hP)
  have hT := isolated_after_reduction hs.isGoodDrawing ht hP hQ
  refine ⟨D', T, inferInstance, inferInstance, Q, groups T, H.support.ncard, hQ.euler hP.euler,
    hT, ordinary_after_reduction ht hP hK hQ hT, ?_⟩
  rw [hQ.card_original, hP.card_original,
    Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe]
  have := ht.heavy
  omega

end SimpleGraph
