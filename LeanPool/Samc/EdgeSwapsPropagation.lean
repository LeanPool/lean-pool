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

public import LeanPool.Samc.EdgeSwapsPreparation

/-! # Propagating gaps through adjacent components -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- An edge at a vertex of C cannot belong to a different F-cycle. -/
lemma not_cycleEdge_at_other_cycle {F : SimpleGraph V}
    {C B : F.ConnectedComponent} (hne : C ≠ B) {v : V} (hv : v ∈ C.supp) (w : V) :
    ¬ CycleEdge F B s(v, w) := by
  intro h
  exact hne (hv.symm.trans (h.2 v (Sym2.mem_mk_left v w)))

/-- A stuck cycle has a gap incident to each specified vertex. -/
lemma gap_at_endpoint_in_factor {G F Γ : SimpleGraph V}
    (hF : IsTwoFactor G F) {v : V} (hv : Endpoint Γ v) :
    ∃ w, F.Adj v w ∧ ¬ Γ.Adj v w := by
  obtain ⟨z, hvz⟩ := (Γ.degree_pos_iff_exists_adj v).mp (by rw [hv]; omega)
  obtain ⟨w, hvw, hwz⟩ := factor_other_neighbor hF v z
  exact ⟨w, hvw, fun h => hwz (hv.unique_neighbor h hvz)⟩

/-- The completed transfer changes no degree away from its four displayed
vertices. This applies to the final edge formula, after the connector cancels. -/
lemma degree_eq_of_edge_replacement {Γ Δ : SimpleGraph V} {a b c d v : V}
    (he : Δ.edgeSet = (Γ.edgeSet \ {s(c, d)}) ∪ {s(a, b)})
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
    Δ.degree v = Γ.degree v := by
  rw [← card_countedNeighbors, ← card_countedNeighbors]
  congr 1
  ext w
  simp only [mem_countedNeighbors, ← SimpleGraph.mem_edgeSet, he]
  simp [hva, hvb, hvc, hvd]

omit [Fintype V] in
lemma ne_of_mem_distinct_cycles {F : SimpleGraph V} {C B : F.ConnectedComponent}
    (hne : C ≠ B) {v w : V} (hv : v ∈ C.supp) (hw : w ∈ B.supp) : v ≠ w := by
  intro h
  subst w
  exact hne (hv.symm.trans hw)

/-- One step backwards on the minimal H-path: prepare the unstuck cycle's
three occupied edges, then transfer a gap out of the adjacent stuck cycle.
The donor gains a degree-two vertex and is therefore unstuck. -/
lemma unstick_adjacent_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hbip : G.IsBipartite) (hF : IsTwoFactor G F) (hΓ : IsState G k Γ)
    (hsub : Γ ≤ F) {C B : F.ConnectedComponent}
    (hadj : (cycleGraph G F).Adj C B) (hC : Stuck G F k Γ C)
    (hB : Unstuck G F k Γ B) :
    ∃ D', IsGapSet G F k D' ∧ BySwaps G k Γ (removeEdges F D') ∧
      Unstuck G F k (removeEdges F D') C ∧
      (∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e) ∧
      ∀ A : F.ConnectedComponent, A ≠ C → A ≠ B →
        ∀ v ∈ A.supp, (removeEdges F D').degree v = Γ.degree v := by
  obtain ⟨hne, y, hyC, x, hxB, hyx⟩ := hadj
  obtain ⟨a, hya, hgap⟩ := gap_at_endpoint_in_factor hF (hC y hyC)
  obtain ⟨Ξ, hΞ, hsΞ, hr, z, hzx, hz2, hx2⟩ :=
    prepare_transfer_receiver hbip hF hΓ hsub B hB hxB
  have hyOut := not_cycleEdge_at_other_cycle hne hyC
  have hCΞ : Stuck G F k Ξ C := by
    intro v hv
    exact (hr.degree_outside v (not_cycleEdge_at_other_cycle hne hv)).trans (hC v hv)
  have hy1 : Endpoint Ξ y := (hr.degree_outside y hyOut).trans (hC y hyC)
  have hgapΞ : ¬ Ξ.Adj y a := fun h => hgap ((hr.occupied_outside (hyOut a)).mp h)
  have ht : TransferEdge G F y x := ⟨hyx, fun he => hne (hyC.symm.trans (he.trans hxB))⟩
  obtain ⟨Δ, htransfer, hreach, hΔ, hedges, _⟩ :=
    transfer_gap_to_degree_two_edge hF hΞ hsΞ hya.symm hzx
      (fun h => hgapΞ h.symm) ht hz2 hx2
  have hyΔ : Δ.degree y = 2 := by
    obtain ⟨w, hyw⟩ := (Ξ.degree_pos_iff_exists_adj y).mp (by rw [hy1]; omega)
    have hwa : w ≠ a := by intro he; subst w; exact hgapΞ hyw
    have hkeep : s(y, w) ≠ s(z, x) := by
      intro he
      have hzB := B.mem_supp_of_adj_mem_supp hxB (hsΞ hzx.symm)
      exact hyOut w (he ▸ cycleEdge_of_adj B hzB (hsΞ hzx))
    have hywΔ : Δ.Adj y w := by
      change s(y, w) ∈ Δ.edgeSet
      rw [hedges]
      exact Or.inl ⟨hyw, hkeep⟩
    have hyaΔ : Δ.Adj y a := by
      change s(y, a) ∈ Δ.edgeSet
      rw [hedges]
      exact Or.inr (Sym2.eq_swap ..)
    exact hΔ.degree_two_of_neighbors hywΔ hyaΔ hwa
  obtain ⟨D', hD', heq⟩ := transfer_preserves_gapSet hF htransfer
  have hgapΔ : ∃ e, CycleEdge F C e ∧ Gap G Δ e := by
    obtain ⟨w, hyw⟩ := (Ξ.degree_pos_iff_exists_adj y).mp (by rw [hy1]; omega)
    have hwC := C.mem_supp_of_adj_mem_supp hyC (hsΞ hyw)
    obtain ⟨q, hwq, hgapq⟩ := gap_at_endpoint_in_factor hF (hCΞ w hwC)
    have hwa : w ≠ a := by intro h; subst w; exact hgapΞ hyw
    refine ⟨s(w, q), cycleEdge_of_adj C hwC hwq, hF.1 hwq, ?_⟩
    change s(w, q) ∉ Δ.edgeSet
    rw [hedges]
    simp [show s(w, q) ∉ Ξ.edgeSet from hgapq, hwa, hyw.ne.symm]
  refine ⟨D', hD', heq ▸ hr.bySwaps.trans hreach, ?_, heq ▸ hgapΔ, ?_⟩
  · rw [← heq]
    intro h
    have hh := h y hyC
    unfold Endpoint at hh
    omega
  · intro A hAC hAB v hv
    rw [← heq]
    have haC := C.mem_supp_of_adj_mem_supp hyC hya
    have hzB := B.mem_supp_of_adj_mem_supp hxB (hsΞ hzx.symm)
    exact (degree_eq_of_edge_replacement hedges
      (ne_of_mem_distinct_cycles hAC hv haC) (ne_of_mem_distinct_cycles hAC hv hyC)
      (ne_of_mem_distinct_cycles hAB hv hzB) (ne_of_mem_distinct_cycles hAB hv hxB)).trans
      (hr.degree_outside v (not_cycleEdge_at_other_cycle hAB hv))

omit [Fintype V] in
/-- Minimal path to a selected class of cycles. The numeric length packages
the paper's minimization and lets a transfer invoke induction on its prefix. -/
lemma shortest_cycle_path {G F : SimpleGraph V} (hconn : G.Connected)
    (C : F.ConnectedComponent) (P : F.ConnectedComponent → Prop) (hex : ∃ B, P B) :
    ∃ n, ∃ B, ∃ W : (cycleGraph G F).Walk C B,
      W.length = n ∧ P B ∧
      ∀ B', ∀ W' : (cycleGraph G F).Walk C B', P B' → n ≤ W'.length := by
  have hexn : ∃ n, ∃ B, ∃ W : (cycleGraph G F).Walk C B, W.length = n ∧ P B := by
    obtain ⟨B, hB⟩ := hex
    obtain ⟨W⟩ := cycleGraph_connected hconn C B
    exact ⟨W.length, B, W, rfl, hB⟩
  obtain ⟨B, W, hlen, hB⟩ := Nat.find_spec hexn
  exact ⟨Nat.find hexn, B, W, hlen, hB,
    fun B' W' hB' => Nat.find_min' hexn ⟨B', W', rfl, hB'⟩⟩

/-- Paragraph 2 of Lemma 2.7: induct on the length of the minimal H-path
to an unstuck cycle. Its penultimate cycle is stuck by minimality. -/
lemma unstick_cycle {G F : SimpleGraph V} {k : ℕ}
    (hconn : G.Connected) (hbip : G.IsBipartite) (hF : IsTwoFactor G F)
    (hroom : 2 * k < Fintype.card V) (D : Finset (Sym2 V))
    (hD : IsGapSet G F k D) (C : F.ConnectedComponent)
    (hC : Stuck G F k (removeEdges F D) C) :
    ∃ D', IsGapSet G F k D' ∧ BySwaps G k (removeEdges F D) (removeEdges F D') ∧
      Unstuck G F k (removeEdges F D') C ∧
      ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e := by
  have bounded : ∀ n, ∀ D : Finset (Sym2 V), IsGapSet G F k D →
      Stuck G F k (removeEdges F D) C →
      (∃ B, ∃ W : (cycleGraph G F).Walk C B,
        W.length ≤ n ∧ Unstuck G F k (removeEdges F D) B) →
      ∃ D', IsGapSet G F k D' ∧ BySwaps G k (removeEdges F D) (removeEdges F D') ∧
        Unstuck G F k (removeEdges F D') C ∧
        ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D') e := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hD hC hex
      obtain ⟨m, B, W, hlen, hB, hmin⟩ := shortest_cycle_path hconn C
        (Unstuck G F k (removeEdges F D)) (exists_unstuck_cycle hD.2.2 hroom)
      have hmn : m ≤ n := by
        obtain ⟨B', W', hn, hB'⟩ := hex
        exact (hmin B' W' hB').trans hn
      have hne : C ≠ B := by intro he; subst B; exact hB hC
      have hnil : ¬ W.Nil := Walk.not_nil_of_ne hne
      have hlast := W.adj_penultimate hnil
      have hstuck : Stuck G F k (removeEdges F D) W.penultimate := by
        by_contra hu'
        have hm := hmin W.penultimate W.dropLast hu'
        have hpos : W.length ≠ 0 := fun hh => hnil (Walk.length_eq_zero_iff.mp hh)
        simp only [Walk.length_dropLast] at hm
        omega
      obtain ⟨E, hE, hr, huE, hgapE, hother⟩ := unstick_adjacent_cycle hbip hF hD.2.2
        (F.deleteEdges_le _) hlast hstuck hB
      by_cases hCA : C = W.penultimate
      · exact ⟨E, hE, hr, hCA ▸ huE, hCA ▸ hgapE⟩
      have hCE : Stuck G F k (removeEdges F E) C := by
        intro v hv
        exact (hother C hCA hne v hv).trans (hC v hv)
      have hlt : W.dropLast.length < n := by
        have hpos : W.length ≠ 0 := fun hh => hnil (Walk.length_eq_zero_iff.mp hh)
        simp only [Walk.length_dropLast]
        omega
      obtain ⟨D', hD', hr', hu', hg'⟩ := ih W.dropLast.length hlt E hE hCE
        ⟨W.penultimate, W.dropLast, le_rfl, huE⟩
      exact ⟨D', hD', hr.trans hr', hu', hg'⟩
  obtain ⟨B, hB⟩ := exists_unstuck_cycle (F := F) hD.2.2 hroom
  obtain ⟨W⟩ := cycleGraph_connected hconn C B
  exact bounded W.length D hD hC ⟨B, W, le_rfl, hB⟩

end Samc
