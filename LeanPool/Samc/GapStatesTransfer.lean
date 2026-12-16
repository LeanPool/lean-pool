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

public import LeanPool.Samc.GapStatesRestriction

/-! The two-swap transfer into the leaf cycle in Lemma 2.9. -/

@[expose] public section
noncomputable section
namespace Samc
namespace GapStates
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Each end of a deleted factor edge is an endpoint of the resulting state. -/
lemma endpoint_of_gap {G T : SimpleGraph V} {k : ℕ}
    (hT : IsTwoFactor G T) {D : Finset (Sym2 V)} (hD : IsGapSet G T k D)
    {a b : V} (hab : s(a, b) ∈ D) : Endpoint (removeEdges T D) a := by
  let Γ := removeEdges T D
  rcases hD.2.2.2.1 a with h | h
  · exact h
  · have hsub : Γ.neighborFinset a ⊆ T.neighborFinset a := by
      intro v hv
      have hadj : Γ.Adj a v := by simpa only [SimpleGraph.mem_neighborFinset] using hv
      simpa only [SimpleGraph.mem_neighborFinset] using hadj.1
    have heq : Γ.neighborFinset a = T.neighborFinset a :=
      Finset.eq_of_subset_of_card_le hsub (by
        simp only [SimpleGraph.card_neighborFinset_eq_degree]
        rw [hT.2, h])
    have hocc : Γ.Adj a b := by
      rw [← SimpleGraph.mem_neighborFinset, heq]
      simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeSet] using hD.1 hab
    have hnot : ¬ Γ.Adj a b := by simp [Γ, removeEdges, hab]
    exact (hnot hocc).elim

/-- Execute exactly +bd-dc, then +ab-bd. The destination edge cd has
degree-two ends, as ensured by the three occupied edges near x in the paper. -/
lemma transfer_clear_destination {G T Γ : SimpleGraph V} {k : ℕ}
    (hT : T ≤ G) (hΓ : IsState G k Γ) (hsub : Γ ≤ T)
    {a b c d : V} (hab : T.Adj a b) (hgap : ¬ Γ.Adj a b)
    (ha : Endpoint Γ a) (hb : Endpoint Γ b) (hcd : Γ.Adj c d)
    (hc : Γ.degree c = 2) (hd : Γ.degree d = 2)
    (htransfer : TransferEdge G T b d) :
    ∃ Γ', TransferAt G T k Γ Γ' a b c d ∧ IsState G k Γ' ∧
      BySwaps G k Γ Γ' ∧
      Γ'.edgeSet = (Γ.edgeSet \ {s(c, d)}) ∪ {s(a, b)} := by
  have hbd : G.Adj b d := htransfer.1
  have hbdnew : ¬ Γ.Adj b d := fun h =>
    htransfer.2 (ConnectedComponent.sound (hsub h).reachable)
  have hcompab := ConnectedComponent.sound hab.reachable
  have hcompcd := ConnectedComponent.sound (hsub hcd).reachable
  have had : a ≠ d := by
    intro h
    apply htransfer.2
    rw [← hcompab, h]
  have hac : a ≠ c := by
    intro h
    apply htransfer.2
    rw [← hcompab, h, hcompcd]
  let Ξ := exchange Γ b d c
  have hfirst : SwapAt G k Γ Ξ b d c :=
    swapAt_exchange hΓ hb hbd hbdnew hcd.symm hc
  obtain ⟨_, hd', _, hother⟩ := exchange_degrees Γ hbd.ne hbdnew hcd.symm
  have ha' : Endpoint Ξ a := by
    change Ξ.degree a = 1
    rw [hother a hab.ne had hac]
    exact ha
  have hgap' : ¬ Ξ.Adj a b := by
    rw [exchange_adj Γ hbd.ne]
    simp [hgap, had, hab.ne]
  have hbd' : Ξ.Adj b d := (exchange_adj Γ hbd.ne).mpr (Or.inr rfl)
  have hd2 : Ξ.degree d = 2 := hd'.trans hd
  let Γ' := exchange Ξ a b d
  have hsecond : SwapAt G k Ξ Γ' a b d :=
    swapAt_exchange hfirst.2.1 ha' (hT hab) hgap' hbd' hd2
  have habbd : s(a, b) ≠ s(b, d) := by
    simp [had, hab.ne]
  have hcd_bd : s(c, d) ≠ s(b, d) := by
    intro he
    have h : Γ.Adj b d := by
      change s(b, d) ∈ Γ.edgeSet
      rw [← he]
      exact hcd
    exact hbdnew h
  have heq : Γ'.edgeSet = (Γ.edgeSet \ {s(c, d)}) ∪ {s(a, b)} := by
    change (exchange (exchange Γ b d c) a b d).edgeSet = _
    rw [exchange_edgeSet _ hab.ne, exchange_edgeSet _ hbd.ne,
      show s(d, c) = s(c, d) from Sym2.eq_swap]
    ext e
    by_cases he : e = s(b, d)
    · subst e
      simp [hbdnew, Ne.symm habbd, Ne.symm hcd_bd]
    · simp [he]
  have hΓ'T : Γ' ≤ T := by
    intro v w h
    have he : s(v, w) ∈ Γ'.edgeSet := h
    rw [heq] at he
    rcases he with h | h
    · exact hsub h.1
    · have he' : s(v, w) = s(a, b) := h
      change s(v, w) ∈ T.edgeSet
      rw [he']
      exact hab
  have hp1 : BySwaps G k Γ Ξ := .single ⟨b, d, c, hfirst⟩
  refine ⟨Γ', ?_, hsecond.2.1, hp1.tail ⟨a, b, d, hsecond⟩, heq⟩
  exact ⟨hsub, hΓ'T, hab, hsub hcd, htransfer, ⟨hT hab, hgap⟩, hcd,
    Ξ, hfirst, hsecond⟩

/-- The completed transfer returns to T and changes precisely one gap:
ab is filled and cd becomes the new gap. -/
lemma transfer_gapSet {G T : SimpleGraph V} {k : ℕ} (hT : IsTwoFactor G T)
    (D : Finset (Sym2 V)) (hD : IsGapSet G T k D)
    {a b c d : V} (hab : s(a, b) ∈ D)
    (hcd : (removeEdges T D).Adj c d)
    (hc : (removeEdges T D).degree c = 2) (hd : (removeEdges T D).degree d = 2)
    (htransfer : TransferEdge G T b d) :
    ∃ D', IsGapSet G T k D' ∧
      BySwaps G k (removeEdges T D) (removeEdges T D') ∧
      TransferAt G T k (removeEdges T D) (removeEdges T D') a b c d ∧
      (D' : Set (Sym2 V)) = ((D : Set (Sym2 V)) \ {s(a, b)}) ∪ {s(c, d)} := by
  have hgap : ¬ (removeEdges T D).Adj a b := by simp [removeEdges, hab]
  have ha := endpoint_of_gap hT hD hab
  have hb := endpoint_of_gap hT hD (a := b) (b := a)
    (by simpa only [Sym2.eq_swap] using hab)
  obtain ⟨Γ', htr, hstate, hpath, heq⟩ := transfer_clear_destination hT.1 hD.2.2
    (fun _ _ h => h.1) (hD.1 hab) hgap ha hb hcd hc hd htransfer
  let D' := missingEdges T Γ'
  have hD' : IsGapSet G T k D' := gapSet_of_state hT htr.2.1 hstate
  have hrestore : removeEdges T D' = Γ' := remove_missingEdges htr.2.1
  refine ⟨D', hD', hrestore ▸ hpath, hrestore ▸ htr, ?_⟩
  ext e
  change e ∈ missingEdges T Γ' ↔ _
  rw [mem_missingEdges, heq]
  have hDsub := hD.1
  have hcdT : s(c, d) ∈ T.edgeSet := hcd.1
  have hcdnot : s(c, d) ∉ D := by
    exact ((SimpleGraph.deleteEdges_adj).mp hcd).2
  simp only [removeEdges, SimpleGraph.edgeSet_deleteEdges, Set.mem_union,
    Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
  have hdistinct : s(a, b) ≠ s(c, d) := fun h ↦ hcdnot (h ▸ hab)
  by_cases h1 : e = s(a, b)
  · subst e
    simp [hdistinct]
  · by_cases h2 : e = s(c, d)
    · subst e
      simp [h1, hcdT]
    · have heT : e ∈ D → e ∈ T.edgeSet := fun h ↦ hDsub h
      simp only [h1, h2, not_false_eq_true, and_true, or_false]
      tauto

end GapStates
end Samc
