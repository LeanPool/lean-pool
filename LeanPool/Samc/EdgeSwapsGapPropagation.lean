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

public import LeanPool.Samc.EdgeSwapsPropagation

/-! # Moving a gap to a gap-free component -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- A cycle without gaps is fully occupied, so every vertex has degree two. -/
lemma degree_two_on_gap_free_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (C : F.ConnectedComponent)
    (hn : ¬ ∃ e, CycleEdge F C e ∧ Gap G Γ e) :
    ∀ v ∈ C.supp, Γ.degree v = 2 := by
  intro v hv
  rcases hΓ.2.1 v with h | h
  · obtain ⟨w, hvw, hgap⟩ := gap_at_endpoint_in_factor hF h
    exact (hn ⟨s(v, w), cycleEdge_of_adj C hv hvw, hF.1 hvw, hgap⟩).elim
  · exact h

lemma no_cycle_gap_of_degree_two {G F Γ : SimpleGraph V}
    (hF : IsTwoFactor G F) (hsub : Γ ≤ F) (C : F.ConnectedComponent)
    (hfull : ∀ v ∈ C.supp, Γ.degree v = 2) :
    ¬ ∃ e, CycleEdge F C e ∧ Gap G Γ e := by
  rintro ⟨e, he, hg⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact hg.2 (factor_edges_occupied_at_degree_two hF hsub
      (hfull a (he.2 a (Sym2.mem_mk_left a b))) he.1)

/-- Move an existing gap on B to its transfer vertex x. If x already sees
a gap there is no preparation; otherwise its two occupied edges give the
guard for the direct application of 2.6 in paragraph 3. -/
lemma gap_to_transfer_vertex {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    (B : F.ConnectedComponent) (hg : ∃ e, CycleEdge F B e ∧ Gap G Γ e)
    {x : V} (hxB : x ∈ B.supp) :
    ∃ Ξ, IsState G k Ξ ∧ Ξ ≤ F ∧
      BySwapsWithin G k {e | CycleEdge F B e} Γ Ξ ∧
      ∃ a, F.Adj a x ∧ ¬ Ξ.Adj a x := by
  by_cases hx : Endpoint Γ x
  · obtain ⟨a, hxa, hgap⟩ := gap_at_endpoint_in_factor hF hx
    exact ⟨Γ, hΓ, hsub, .refl, a, hxa.symm, fun h => hgap h.symm⟩
  have hx2 : Γ.degree x = 2 := (hΓ.2.1 x).resolve_left hx
  obtain ⟨a, hxa, _⟩ := factor_other_neighbor hF x x
  obtain ⟨d, hxd, hda⟩ := factor_other_neighbor hF x a
  obtain ⟨E, hE, haE, hr⟩ := cover_cycle_edge_with_occupied_neighbor hF hΓ hsub B hg hxB
    (factor_edges_occupied_at_degree_two hF hsub hx2 hxa)
    (factor_edges_occupied_at_degree_two hF hsub hx2 hxd) hda.symm
  refine ⟨removeEdges F E, hE.2.2, F.deleteEdges_le _, hr, a, hxa.symm, ?_⟩
  simp [removeEdges, SimpleGraph.deleteEdges_adj, Sym2.eq_swap, haE]

/-- One step backwards on the minimal path to a gap-bearing cycle: move
its gap to the transfer vertex, then transfer it to the preceding full
cycle. That cycle now has a gap and is still unstuck; other cycles are fixed. -/
lemma gap_to_adjacent_full_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {C B : F.ConnectedComponent} (hadj : (cycleGraph G F).Adj C B)
    (hn : ¬ ∃ e, CycleEdge F C e ∧ Gap G Γ e)
    (hg : ∃ e, CycleEdge F B e ∧ Gap G Γ e) :
    ∃ D', IsGapSet G F k D' ∧ BySwaps G k Γ (removeEdges F D') ∧
      Unstuck G F k (removeEdges F D') C ∧
      (∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e) ∧
      ∀ A : F.ConnectedComponent, A ≠ C → A ≠ B →
        ∀ v ∈ A.supp, (removeEdges F D').degree v = Γ.degree v := by
  obtain ⟨hne, y, hyC, x, hxB, hyx⟩ := hadj
  have hfull := degree_two_on_gap_free_cycle hF hΓ C hn
  obtain ⟨Ξ, hΞ, hsΞ, hr, a, hax, hgap⟩ := gap_to_transfer_vertex hF hΓ hsub B hg hxB
  have hfullΞ : ∀ v ∈ C.supp, Ξ.degree v = 2 := by
    intro v hv
    exact (hr.degree_outside v (not_cycleEdge_at_other_cycle hne hv)).trans (hfull v hv)
  obtain ⟨z, hyz, _⟩ := factor_other_neighbor hF y y
  have hzC := C.mem_supp_of_adj_mem_supp hyC hyz
  have hzyΞ := factor_edges_occupied_at_degree_two hF hsΞ (hfullΞ z hzC) hyz.symm
  have ht : TransferEdge G F x y :=
    ⟨hyx.symm, fun he => hne (hyC.symm.trans (he.symm.trans hxB))⟩
  obtain ⟨Δ, htransfer, hreach, hΔ, hedges, htarget⟩ :=
    transfer_gap_to_degree_two_edge hF hΞ hsΞ hax hzyΞ hgap ht
      (hfullΞ z hzC) (hfullΞ y hyC)
  have haB := B.mem_supp_of_adj_mem_supp hxB hax.symm
  have huΔ : Unstuck G F k Δ C := by
    obtain ⟨w, hzw, hwy⟩ := factor_other_neighbor hF z y
    have hwC := C.mem_supp_of_adj_mem_supp hzC hzw
    have hwΔ : Δ.degree w = 2 :=
      (degree_eq_of_edge_replacement hedges
        (ne_of_mem_distinct_cycles hne hwC haB) (ne_of_mem_distinct_cycles hne hwC hxB)
        hzw.ne.symm hwy).trans (hfullΞ w hwC)
    intro h
    have hh := h w hwC
    unfold Endpoint at hh
    omega
  obtain ⟨D', hD', heq⟩ := transfer_preserves_gapSet hF htransfer
  refine ⟨D', hD', heq ▸ hr.bySwaps.trans hreach, heq ▸ huΔ,
    ⟨s(z, y), cycleEdge_of_adj C hzC hyz.symm, heq ▸ htarget⟩, ?_⟩
  intro A hAC hAB v hv
  rw [← heq]
  exact (degree_eq_of_edge_replacement hedges
    (ne_of_mem_distinct_cycles hAB hv haB) (ne_of_mem_distinct_cycles hAB hv hxB)
    (ne_of_mem_distinct_cycles hAC hv hzC) (ne_of_mem_distinct_cycles hAC hv hyC)).trans
    (hr.degree_outside v (not_cycleEdge_at_other_cycle hAB hv))

/-- Paragraph 3 of Lemma 2.7: induct on the minimal H-path to a cycle with
a gap. Its preceding cycles are full, and a transfer shortens that path. -/
lemma bring_gap_to_gap_free_cycle {G F : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hconn : G.Connected) (hF : IsTwoFactor G F)
    (D : Finset (Sym2 V)) (hD : IsGapSet G F k D) (C : F.ConnectedComponent)
    (hn : ¬ ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e) :
    ∃ D', IsGapSet G F k D' ∧ BySwaps G k (removeEdges F D) (removeEdges F D') ∧
      Unstuck G F k (removeEdges F D') C ∧
      ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e := by
  have bounded : ∀ n, ∀ D : Finset (Sym2 V), IsGapSet G F k D →
      (¬ ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e) →
      (∃ B, ∃ W : (cycleGraph G F).Walk C B, W.length ≤ n ∧
        ∃ e, CycleEdge F B e ∧ Gap G (removeEdges F D) e) →
      ∃ D', IsGapSet G F k D' ∧ BySwaps G k (removeEdges F D) (removeEdges F D') ∧
        Unstuck G F k (removeEdges F D') C ∧
        ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hD hn hex
      obtain ⟨m, B, W, hlen, hB, hmin⟩ := shortest_cycle_path hconn C
        (fun B => ∃ e, CycleEdge F B e ∧ Gap G (removeEdges F D) e)
        (exists_gap_cycle hk hF hD)
      have hmn : m ≤ n := by
        obtain ⟨B', W', hn', hB'⟩ := hex
        exact (hmin B' W' hB').trans hn'
      have hne : C ≠ B := by intro he; subst B; exact hn hB
      have hnil : ¬ W.Nil := Walk.not_nil_of_ne hne
      have hpos : W.length ≠ 0 := fun hh => hnil (Walk.length_eq_zero_iff.mp hh)
      have hlast := W.adj_penultimate hnil
      have hfull : ¬ ∃ e, CycleEdge F W.penultimate e ∧ Gap G (removeEdges F D) e := by
        intro hg
        have hm := hmin W.penultimate W.dropLast hg
        simp only [Walk.length_dropLast] at hm
        omega
      obtain ⟨E, hE, hr, huE, hgE, hother⟩ := gap_to_adjacent_full_cycle hF hD.2.2
        (F.deleteEdges_le _) hlast hfull hB
      by_cases hCA : C = W.penultimate
      · exact ⟨E, hE, hr, hCA ▸ huE, hCA ▸ hgE⟩
      have hnE : ¬ ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F E) e := by
        apply no_cycle_gap_of_degree_two hF (F.deleteEdges_le _) C
        intro v hv
        exact (hother C hCA hne v hv).trans (degree_two_on_gap_free_cycle hF hD.2.2 C hn v hv)
      have hlt : W.dropLast.length < n := by
        simp only [Walk.length_dropLast]
        omega
      obtain ⟨D', hD', hr', hu', hg'⟩ := ih W.dropLast.length hlt E hE hnE
        ⟨W.penultimate, W.dropLast, le_rfl, hgE⟩
      exact ⟨D', hD', hr.trans hr', hu', hg'⟩
  obtain ⟨B, hB⟩ := exists_gap_cycle hk hF hD
  obtain ⟨W⟩ := cycleGraph_connected hconn C B
  exact bounded W.length D hD hn ⟨B, W, le_rfl, hB⟩

end Samc
