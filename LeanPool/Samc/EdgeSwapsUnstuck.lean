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

public import LeanPool.Samc.EdgeSwapsCycleCover

/-! # Moving gaps around a cycle with a non-endpoint -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The preparation when the target has no occupied neighbor: start at an
adjacent gap and follow the cycle to a degree-two vertex. Applying 2.6 fills
that gap and makes its starting vertex degree two, without leaving the cycle. -/
lemma fill_gap_on_unstuck_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    (C : F.ConnectedComponent) (hunstuck : Unstuck G F k Γ C)
    {a b : V} (haC : a ∈ C.supp) (hab : F.Adj a b) (hgap : ¬ Γ.Adj a b) :
    ∃ Δ, IsState G k Δ ∧ Δ ≤ F ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ Δ ∧ Δ.degree a = 2 ∧
      ∃ e, CycleEdge F C e ∧ Gap G Δ e := by
  have ha : Endpoint Γ a := (endpoints_of_factor_gap hF hΓ hsub hab hgap).1
  have hvex : ∃ v ∈ C.supp, ¬ Endpoint Γ v := by
    simpa only [Unstuck, Stuck, not_forall, exists_prop] using hunstuck
  obtain ⟨v, hvC, hv⟩ := hvex
  have hv2 : Γ.degree v = 2 := (hΓ.2.1 v).resolve_left hv
  have hva : v ≠ a := by intro h; subst v; exact hv ha
  obtain ⟨W, hW, hsnd, hverts⟩ := factor_cycle_starting_with hF C haC hab
  have hvW : v ∈ W.support := W.mem_verts_toSubgraph.mp (hverts ▸ hvC)
  let P := W.takeUntil v hvW
  have hp : P.IsPath := hW.isPath_takeUntil hvW
  have hPnil : ¬ P.Nil := Walk.not_nil_of_ne hva.symm
  have hPsnd : P.snd = b := (W.snd_takeUntil hva hvW).trans hsnd
  have hfirst : P.edges.head? = some s(a, b) := by
    rw [List.head?_eq_some_head (Walk.edges_eq_nil.not.mpr hPnil),
      Walk.head_edges_eq_mk_start_snd, hPsnd]
  let e := s(P.penultimate, v)
  have hlast : P.edges.getLast? = some e := by
    rw [List.getLast?_eq_some_getLast (Walk.edges_eq_nil.not.mpr hPnil),
      Walk.getLast_edges_eq_mk_penultimate_end]
  have hlastF : F.Adj P.penultimate v := P.adj_penultimate hPnil
  have hlastΓ : Γ.Adj P.penultimate v :=
    (factor_edges_occupied_at_degree_two hF hsub hv2 hlastF.symm).symm
  obtain ⟨d, hvdF, hd⟩ := factor_other_neighbor hF v P.penultimate
  have hvdΓ := factor_edges_occupied_at_degree_two hF hsub hv2 hvdF
  have hguard_ne : s(v, d) ≠ e := by
    dsimp [e]
    simp [hd, hlastF.ne.symm]
  have hi : InteriorEdgesContained Γ (P.mapLe hF.1) := by
    simpa [InteriorEdgesContained, Walk.edgeSet] using factor_path_interior hF hsub P hp
  obtain ⟨Δ, hΔ, hr, hfilled, htarget⟩ := gap_transport_first_double_induction hΓ
    (P.mapLe hF.1) (by simpa using hp) s(a, b) e (by simpa using hfirst)
    (by simpa using hlast) hgap ha hlastΓ d hvdΓ hguard_ne hi
  have hrP : BySwapsWithin G k P.edgeSet Γ Δ := by simpa using hr
  obtain ⟨w, hawΓ⟩ := (Γ.degree_pos_iff_exists_adj a).mp (by rw [ha]; omega)
  have hwb : w ≠ b := by intro h; subst w; exact hgap hawΓ
  have hawOut : s(a, w) ∉ P.edgeSet := by
    intro h
    exact hwb ((hp.eq_snd_of_mem_edges h).trans hPsnd)
  have hawΔ : Δ.Adj a w := (hrP.occupied_outside hawOut).mpr hawΓ
  refine ⟨Δ, hΔ, hrP.le_factor P.edgeSet_subset_edgeSet hsub,
    hrP.mono (walk_edges_in_cycle C P haC),
    hΔ.degree_two_of_neighbors hawΔ hfilled hwb, e, ?_, htarget⟩
  exact walk_edges_in_cycle C P haC e (List.mem_of_getLast? hlast)

/-- The full first paragraph of Lemma 2.7. If the target already has an
occupied neighbor, transport directly. Otherwise fill an adjacent gap toward
a degree-two vertex first, then perform the preceding direct transport. -/
lemma cover_edge_on_unstuck_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    (C : F.ConnectedComponent) (hunstuck : Unstuck G F k Γ C)
    (hgap : ∃ e, CycleEdge F C e ∧ Gap G Γ e)
    {a b : V} (haC : a ∈ C.supp) (hab : Γ.Adj a b) :
    ∃ D', IsGapSet G F k D' ∧ s(a, b) ∈ D' ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ (removeEdges F D') := by
  by_cases ha2 : Γ.degree a = 2
  · obtain ⟨d, hadF, hdb⟩ := factor_other_neighbor hF a b
    exact cover_cycle_edge_with_occupied_neighbor hF hΓ hsub C hgap haC hab
      (factor_edges_occupied_at_degree_two hF hsub ha2 hadF) hdb.symm
  by_cases hb2 : Γ.degree b = 2
  · obtain ⟨d, hbdF, hda⟩ := factor_other_neighbor hF b a
    obtain ⟨D', hD', hf, hr⟩ := cover_cycle_edge_with_occupied_neighbor hF hΓ hsub C hgap
      (C.mem_supp_of_adj_mem_supp haC (hsub hab)) hab.symm
      (factor_edges_occupied_at_degree_two hF hsub hb2 hbdF) hda.symm
    exact ⟨D', hD', by simpa only [Sym2.eq_swap] using hf, hr⟩
  have ha : Endpoint Γ a := (hΓ.2.1 a).resolve_right ha2
  obtain ⟨x, hax, hxb⟩ := factor_other_neighbor hF a b
  have haxGap : ¬ Γ.Adj a x := fun h => hxb (ha.unique_neighbor h hab)
  obtain ⟨Δ, hΔ, hΔsub, hr, haΔ, hgapΔ⟩ :=
    fill_gap_on_unstuck_cycle hF hΓ hsub C hunstuck haC hax haxGap
  have habΔ := factor_edges_occupied_at_degree_two hF hΔsub haΔ (hsub hab)
  obtain ⟨d, hadF, hdb⟩ := factor_other_neighbor hF a b
  obtain ⟨D', hD', hf, hr'⟩ := cover_cycle_edge_with_occupied_neighbor hF hΔ hΔsub C hgapΔ
    haC habΔ (factor_edges_occupied_at_degree_two hF hΔsub haΔ hadF) hdb.symm
  exact ⟨D', hD', hf, hr.trans hr'⟩

end Samc
