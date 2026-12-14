/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.EdgeSwapsUnstuck

/-! # Preparing the receiving component for a gap transfer -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The two color classes of a finite bipartite 2-factor have equal size,
so its vertex count is even. Applied to a component, this is the cycle
parity observation in the second paragraph of Lemma 2.7. -/
lemma even_card_of_bipartite_two_regular {F : SimpleGraph V}
    (hb : F.IsBipartite) (hd : ∀ v, F.degree v = 2) : Even (Fintype.card V) := by
  obtain ⟨s, t, hst⟩ := hb.exists_isBipartiteWith
  have hcover : s ∪ t = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj v).mp (by rw [hd]; omega)
    exact F.isBipartiteWith_support_subset hst ⟨w, hw⟩
  have hst' : F.IsBipartiteWith (s.toFinset : Set V) (t.toFinset : Set V) := by
    simpa using hst
  have hc := F.isBipartiteWith_sum_degrees_eq hst'
  simp only [hd, Finset.sum_const, smul_eq_mul] at hc
  have heq : s.toFinset.card = t.toFinset.card := by omega
  have hu : s.toFinset ∪ t.toFinset = Finset.univ := by
    apply Finset.coe_injective
    simpa using hcover
  have hdis : Disjoint s.toFinset t.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hst.disjoint
  refine ⟨s.toFinset.card, ?_⟩
  rw [← Finset.card_univ, ← hu, Finset.card_union_of_disjoint hdis, heq]

/-- An unstuck even cycle has at least two degree-two vertices: if a is
the only one, the degree sum on that cycle is its even size plus one. -/
lemma other_degree_two_on_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hb : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent) {a : V}
    (ha : a ∈ C.supp) (ha2 : Γ.degree a = 2) :
    ∃ v ∈ C.supp, v ≠ a ∧ Γ.degree v = 2 := by
  let FC := F.induce C.supp
  let GC := Γ.induce C.supp
  have hFd : ∀ v : C.supp, FC.degree v = 2 := by
    intro v
    rw [degree_induce_of_neighborSet_subset (fun w hw =>
      C.mem_supp_of_adj_mem_supp v.property hw), hF.2]
  have hGd : ∀ v : C.supp, GC.degree v = Γ.degree v := by
    intro v
    exact degree_induce_of_neighborSet_subset (fun w hw =>
      C.mem_supp_of_adj_mem_supp v.property (hsub hw))
  have hbF : FC.IsBipartite := by
    obtain ⟨color, hc⟩ := hb
    exact ⟨fun v => color v.val, fun h => hc (hF.1 h)⟩
  obtain ⟨m, hm⟩ := even_card_of_bipartite_two_regular hbF hFd
  by_contra! hn
  have hd : ∀ v : C.supp, GC.degree v = 1 + if v = ⟨a, ha⟩ then 1 else 0 := by
    intro v
    rw [hGd]
    by_cases h : v = ⟨a, ha⟩
    · subst v; simp [ha2]
    · have hv : (v : V) ≠ a := fun he => h (Subtype.ext he)
      have he := (hΓ.2.1 v).resolve_right (hn v v.property hv)
      simp [h, he]
  have hs := GC.sum_degrees_eq_twice_card_edges
  simp_rw [hd] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  omega

/-- Fill a chosen gap by following a simple F-path to a degree-two vertex.
The other edge at the starting vertex is outside the path and stays occupied. -/
lemma fill_gap_along_factor_path {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {a b v : V} (hab : F.Adj a b) (hgap : ¬ Γ.Adj a b)
    (P : F.Walk a v) (hp : P.IsPath) (hPsnd : P.snd = b)
    (hv2 : Γ.degree v = 2) (hav : a ≠ v) :
    ∃ Δ, IsState G k Δ ∧ Δ ≤ F ∧ BySwapsWithin G k P.edgeSet Γ Δ ∧
      Δ.degree a = 2 := by
  have hnil : ¬ P.Nil := Walk.not_nil_of_ne hav
  have ha := (endpoints_of_factor_gap hF hΓ hsub hab hgap).1
  have hfirst : P.edges.head? = some s(a, b) := by
    rw [List.head?_eq_some_head (Walk.edges_eq_nil.not.mpr hnil),
      Walk.head_edges_eq_mk_start_snd, hPsnd]
  let e := s(P.penultimate, v)
  have hlast : P.edges.getLast? = some e := by
    rw [List.getLast?_eq_some_getLast (Walk.edges_eq_nil.not.mpr hnil),
      Walk.getLast_edges_eq_mk_penultimate_end]
  have hlastF := P.adj_penultimate hnil
  have hlastΓ := (factor_edges_occupied_at_degree_two hF hsub hv2 hlastF.symm).symm
  obtain ⟨d, hvd, hd⟩ := factor_other_neighbor hF v P.penultimate
  have hguard := factor_edges_occupied_at_degree_two hF hsub hv2 hvd
  have hi : InteriorEdgesContained Γ (P.mapLe hF.1) := by
    simpa [InteriorEdgesContained, Walk.edgeSet] using factor_path_interior hF hsub P hp
  obtain ⟨Δ, hΔ, hr, hfilled, _⟩ := gap_transport_first_double_induction hΓ
    (P.mapLe hF.1) (by simpa using hp) s(a, b) e (by simpa using hfirst)
    (by simpa using hlast) hgap ha hlastΓ d hguard
    (by dsimp [e]; simp [hd, hlastF.ne.symm]) hi
  have hrP : BySwapsWithin G k P.edgeSet Γ Δ := by simpa using hr
  obtain ⟨w, haw⟩ := (Γ.degree_pos_iff_exists_adj a).mp (by rw [ha]; omega)
  have hwb : w ≠ b := by intro h; subst w; exact hgap haw
  have hout : s(a, w) ∉ P.edgeSet := fun h => hwb ((hp.eq_snd_of_mem_edges h).trans hPsnd)
  exact ⟨Δ, hΔ, hrP.le_factor P.edgeSet_subset_edgeSet hsub, hrP,
    hΔ.degree_two_of_neighbors ((hrP.occupied_outside hout).mpr haw) hfilled hwb⟩

/-- Fill the gap at b along the direction away from its occupied neighbor a,
stopping at another degree-two vertex before a. Thus a remains degree two.
This is the second of the at most two applications of 2.6 in paragraph 2. -/
lemma fill_gap_preserving_neighbor {G F Γ : SimpleGraph V} {k : ℕ}
    (hbip : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent) {a b c : V}
    (haC : a ∈ C.supp) (ha2 : Γ.degree a = 2) (hab : Γ.Adj a b)
    (hbc : F.Adj b c) (hgap : ¬ Γ.Adj b c) :
    ∃ Δ, IsState G k Δ ∧ Δ ≤ F ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ Δ ∧
      Δ.degree a = 2 ∧ Δ.degree b = 2 := by
  have hbC := C.mem_supp_of_adj_mem_supp haC (hsub hab)
  have hca : c ≠ a := by intro h; subst c; exact hgap hab.symm
  have hb1 := (endpoints_of_factor_gap hF hΓ hsub hbc hgap).1
  obtain ⟨v, hvC, hva, hv2⟩ := other_degree_two_on_cycle hbip hF hΓ hsub C haC ha2
  have hvb : v ≠ b := by intro h; subst v; unfold Endpoint at hb1; omega
  obtain ⟨W, hW, hsnd, hverts⟩ := factor_cycle_starting_with hF C hbC hbc
  have hbaW : a ∈ W.toSubgraph.neighborSet b :=
    (hW.adj_toSubgraph_iff_of_isCycles (factor_isCycles hF) (hverts ▸ hbC) a).mpr
      (hsub hab.symm)
  rw [hW.neighborSet_toSubgraph_endpoint, Set.mem_insert_iff, Set.mem_singleton_iff,
    hsnd] at hbaW
  have hpen : W.penultimate = a := (hbaW.resolve_left hca.symm).symm
  let P := W.dropLast
  have hP : P.IsPath := hW.isPath_dropLast
  have hvW : v ∈ W.support := W.mem_verts_toSubgraph.mp (hverts ▸ hvC)
  have hvP : v ∈ P.support := by
    have hh := W.support_dropLast_concat hW.not_nil
    rw [← hh, List.mem_append, List.mem_singleton] at hvW
    exact hvW.resolve_right hvb
  let Q := P.takeUntil v hvP
  have hQ : Q.IsPath := hP.takeUntil hvP
  have hQsnd : Q.snd = c := by
    rw [Walk.snd_takeUntil hvb, Walk.snd_dropLast_eq_snd (by have := hW.three_le_length; omega),
      hsnd]
  have haOut : a ∉ Q.support := by
    have hh := Walk.endpoint_notMem_support_takeUntil hP hvP (hpen ▸ hva.symm)
    simpa only [hpen] using hh
  obtain ⟨Δ, hΔ, hΔsub, hr, hbΔ⟩ := fill_gap_along_factor_path hF hΓ hsub hbc hgap
    Q hQ hQsnd hv2 hvb.symm
  exact ⟨Δ, hΔ, hΔsub, hr.mono (walk_edges_in_cycle C Q hbC),
    (hr.degree_outside a (path_edge_not_incident Q haOut)).trans ha2, hbΔ⟩

/-- Arrange e0,e1,e2 all occupied at any chosen transfer vertex x on an
unstuck cycle. First fill the gap at x, then fill the gap at the other end
of the occupied middle edge, preserving x by the even-cycle argument. -/
lemma prepare_transfer_receiver {G F Γ : SimpleGraph V} {k : ℕ}
    (hbip : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) (C : F.ConnectedComponent) (hu : Unstuck G F k Γ C)
    {x : V} (hxC : x ∈ C.supp) :
    ∃ Δ, IsState G k Δ ∧ Δ ≤ F ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ Δ ∧
      ∃ z, Δ.Adj z x ∧ Δ.degree z = 2 ∧ Δ.degree x = 2 := by
  have hxpos : 0 < Γ.degree x := by rcases hΓ.2.1 x with h | h <;> omega
  obtain ⟨z, hxz⟩ := (Γ.degree_pos_iff_exists_adj x).mp hxpos
  have hfirst : ∃ Ξ, IsState G k Ξ ∧ Ξ ≤ F ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ Ξ ∧ Ξ.degree x = 2 := by
    by_cases hx : Γ.degree x = 2
    · exact ⟨Γ, hΓ, hsub, .refl, hx⟩
    have hx1 : Endpoint Γ x := (hΓ.2.1 x).resolve_right hx
    obtain ⟨z, hxz⟩ := (Γ.degree_pos_iff_exists_adj x).mp (by rw [hx1]; omega)
    obtain ⟨b, hxb, hbz⟩ := factor_other_neighbor hF x z
    have hgap : ¬ Γ.Adj x b := fun h => hbz (hx1.unique_neighbor h hxz)
    obtain ⟨Ξ, hΞ, hs, hr, hxΞ, _⟩ := fill_gap_on_unstuck_cycle hF hΓ hsub C hu hxC hxb hgap
    exact ⟨Ξ, hΞ, hs, hr, hxΞ⟩
  obtain ⟨Ξ, hΞ, hs, hr, hxΞ⟩ := hfirst
  have hxz : Ξ.Adj x z := factor_edges_occupied_at_degree_two hF hs hxΞ (hsub hxz)
  by_cases hz : Ξ.degree z = 2
  · exact ⟨Ξ, hΞ, hs, hr, z, hxz.symm, hz, hxΞ⟩
  have hz1 : Endpoint Ξ z := (hΞ.2.1 z).resolve_right hz
  obtain ⟨b, hzb, hbx⟩ := factor_other_neighbor hF z x
  have hgap : ¬ Ξ.Adj z b := fun h => hbx (hz1.unique_neighbor h hxz.symm)
  obtain ⟨Δ, hΔ, hΔsub, hr', hxΔ, hzΔ⟩ :=
    fill_gap_preserving_neighbor hbip hF hΞ hs C hxC hxΞ hxz hzb hgap
  exact ⟨Δ, hΔ, hΔsub, hr.trans hr', z,
    factor_edges_occupied_at_degree_two hF hΔsub hzΔ (hs hxz.symm), hzΔ, hxΔ⟩

end Samc
