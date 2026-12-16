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

public import LeanPool.Samc.GapTransportFirstDouble

/-! # Inductive construction of the gap-transport sequence -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Lemma 2.6's induction after the alternating case. First fill the initial
gap by the backward slides on the prefix ending at the first double occupancy;
only then recurse on the shorter suffix starting with the newly created gap.
The head/last encoding here is equivalent to the edge-list encoding in the
frozen statement. The occupied guard is never changed. -/
lemma gap_transport_first_double_induction {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    (e₀ eₙ : Sym2 V) (hfirst : P.edges.head? = some e₀)
    (hlast : P.edges.getLast? = some eₙ) (hgap : ¬ Occupied Γ e₀)
    (ha : Endpoint Γ a) (hocc : Occupied Γ eₙ)
    (d : V) (hguard : Γ.Adj b d) (hguard_ne : s(b, d) ≠ eₙ)
    (hinside : InteriorEdgesContained Γ P) :
    ∃ Δ, IsState G k Δ ∧ BySwapsWithin G k P.edgeSet Γ Δ ∧
      Occupied Δ e₀ ∧ Gap G Δ eₙ := by
  rcases first_double_occupancy hΓ P hp e₀ eₙ hfirst hlast hgap ha hocc hinside with
    halt | hsplit
  · exact alternating_gap_transport hΓ halt hp d hguard hguard_ne
  · obtain ⟨u, v, Q, R, huv, hsplit, halt, hnext, hQ, hR⟩ := hsplit
    let A := Q.concat huv
    let S := R.cons huv
    have hP : P = A.append R := by simpa only [A, Walk.concat_append] using hsplit
    have hpAR : (A.append R).IsPath := hP ▸ hp
    have hpQS : (Q.append S).IsPath := hsplit ▸ hp
    have hpA : A.IsPath := hpAR.of_append_left
    have hpS : S.IsPath := hpQS.of_append_right
    have huR : u ∉ R.support := (Walk.cons_isPath_iff huv R).mp hpS |>.2
    have hnext_ne : s(v, R.snd) ≠ s(u, v) := by
      intro he
      rcases Sym2.eq_iff.mp he with he | he
      · exact huv.ne he.1.symm
      · exact huR (he.2 ▸ R.getVert_mem_support 1)
    obtain ⟨Δ, hΔ, hprefix, hfilled, hnewgap⟩ :=
      alternating_gap_transport hΓ halt hpA R.snd hnext hnext_ne
    have hAinside : InteriorEdgesContained Γ A :=
      (hP ▸ hinside).append_left A R hpAR
    have huΔ : Endpoint Δ u := endpoint_at_last_path_gap hΔ Q huv hQ hpA
      (hprefix.interior A hAinside) hnewgap.2
    have hbA : b ∉ A.support := by
      intro hb
      exact hpAR.disjoint_support_of_append hR hb R.tail.end_mem_support
    have hguardOut : s(b, d) ∉ A.edgeSet := path_edge_not_incident A hbA d
    have hlastR : R.edges.getLast? = some eₙ := by
      rw [hP, Walk.edges_append,
        List.getLast?_append_of_ne_nil _ (Walk.edges_eq_nil.not.mpr hR)] at hlast
      exact hlast
    have htargetOut : eₙ ∉ A.edgeSet := by
      have heq : s(R.penultimate, b) = eₙ := by
        simpa using List.getLast_of_getLast?_eq_some hlastR
      rw [← heq, show s(R.penultimate, b) = s(b, R.penultimate) from Sym2.eq_swap]
      exact path_edge_not_incident A hbA _
    have hASub : A.edgeSet ⊆ P.edgeSet := by
      rw [hP, Walk.edgeSet_append]
      exact Set.subset_union_left
    have hSSub : S.edgeSet ⊆ P.edgeSet := by
      rw [hsplit, Walk.edgeSet_append]
      exact Set.subset_union_right
    have hΔinside : InteriorEdgesContained Δ S :=
      (hsplit ▸ (hprefix.mono hASub).interior P hinside).append_right Q S hpQS
    have hfirstS : S.edges.head? = some s(u, v) := by simp [S]
    have hlastS : S.edges.getLast? = some eₙ := by
      change ([s(u, v)] ++ R.edges).getLast? = some eₙ
      rw [List.getLast?_append_of_ne_nil _ (Walk.edges_eq_nil.not.mpr hR)]
      exact hlastR
    have hshort : S.length < P.length := by
      have hpos : 0 < Q.length := Walk.not_nil_iff_lt_length.mp hQ
      rw [hsplit, Walk.length_append]
      change S.length < Q.length + S.length
      omega
    obtain ⟨Ξ, hΞ, hsuffix, _, htarget⟩ :=
      gap_transport_first_double_induction hΔ S hpS s(u, v) eₙ hfirstS hlastS
        hnewgap.2 huΔ ((hprefix.occupied_outside htargetOut).mpr hocc)
        d ((hprefix.occupied_outside hguardOut).mpr hguard) hguard_ne hΔinside
    have he₀Q : e₀ ∈ Q.edges := by
      have hf : Q.edges.head? = some e₀ := by
        cases Q with
        | nil => exact (hQ Walk.Nil.nil).elim
        | cons hadj Q => simpa [hsplit] using hfirst
      exact List.mem_of_head? hf
    have he₀S : e₀ ∉ S.edgeSet := by
      intro he
      exact ((Walk.isTrail_append Q S).mp hpQS.isTrail).2.2 he₀Q he
    exact ⟨Ξ, hΞ, (hprefix.mono hASub).trans (hsuffix.mono hSSub),
      (hsuffix.occupied_outside he₀S).mpr hfilled, htarget⟩
termination_by P.length

end Samc
