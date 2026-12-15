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

public import LeanPool.Samc.SwapBasics

/-! # Local edge and degree properties of two-factors -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- A degree-two vertex of a state inside F occupies both F-edges.
This is used throughout the cycle and transfer cases of Lemma 2.7. -/
lemma factor_edges_occupied_at_degree_two {G F Γ : SimpleGraph V}
    (hF : IsTwoFactor G F) (hsub : Γ ≤ F) {v : V} (hv : Γ.degree v = 2)
    {w : V} (hvw : F.Adj v w) : Γ.Adj v w := by
  have hs : countedNeighbors Γ v ⊆ countedNeighbors F v := by
    intro w hw
    exact (mem_countedNeighbors _ _ _).mpr (hsub ((mem_countedNeighbors _ _ _).mp hw))
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [card_countedNeighbors, card_countedNeighbors, hF.2 v, hv])
  exact (mem_countedNeighbors _ _ _).mp (he ▸ (mem_countedNeighbors F v w).mpr hvw)

/-- Both ends of a missing F-edge are endpoints in a deleted-factor state. -/
lemma endpoints_of_factor_gap {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {a b : V} (hab : F.Adj a b) (hgap : ¬ Γ.Adj a b) : Endpoint Γ a ∧ Endpoint Γ b := by
  constructor
  · rcases hΓ.2.1 a with h | h
    · exact h
    · exact (hgap (factor_edges_occupied_at_degree_two hF hsub h hab)).elim
  · rcases hΓ.2.1 b with h | h
    · exact h
    · exact (hgap (factor_edges_occupied_at_degree_two hF hsub h hab.symm).symm).elim

/-- Every vertex of a 2-factor has an F-neighbor other than a specified one. -/
lemma factor_other_neighbor {G F : SimpleGraph V} (hF : IsTwoFactor G F) (v w : V) :
    ∃ z, F.Adj v z ∧ z ≠ w := by
  by_contra! hn
  have hs : countedNeighbors F v ⊆ {w} := by
    intro z hz
    exact Finset.mem_singleton.mpr (hn z ((mem_countedNeighbors _ _ _).mp hz))
  have hc := Finset.card_le_card hs
  rw [card_countedNeighbors, hF.2 v, Finset.card_singleton] at hc
  omega

omit [Fintype V] in
/-- Bipartiteness excludes the triangle that could collapse a displayed
four-vertex slide when it is chosen inside an F-cycle. -/
lemma bipartite_no_triangle {G : SimpleGraph V} (hG : G.IsBipartite)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  obtain ⟨color, hcolor⟩ := hG
  have h₁ := hcolor hab
  have h₂ := hcolor hbc
  have h₃ := hcolor hca
  change color a ≠ color b at h₁
  change color b ≠ color c at h₂
  change color c ≠ color a at h₃
  omega

omit [Fintype V] in
/-- An F-edge at a vertex of a component is an edge of that cycle. -/
lemma cycleEdge_of_adj {F : SimpleGraph V} (C : F.ConnectedComponent)
    {a b : V} (ha : a ∈ C.supp) (hab : F.Adj a b) : CycleEdge F C s(a, b) := by
  refine ⟨hab, ?_⟩
  intro v hv
  rcases (Sym2.mem_iff.mp hv) with rfl | rfl
  · exact ha
  · exact C.mem_supp_of_adj_mem_supp ha hab

omit [Fintype V] in
/-- A host walk projects to reachability in H, omitting steps inside a
single F-cycle. This proves the connectivity observation before Lemma 2.7. -/
lemma cycleGraph_reachable_of_walk {G F : SimpleGraph V} {a b : V} (P : G.Walk a b) :
    (cycleGraph G F).Reachable (F.connectedComponentMk a) (F.connectedComponentMk b) := by
  induction P with
  | nil => exact .refl _
  | @cons a b c hab P ih =>
    by_cases heq : F.connectedComponentMk a = F.connectedComponentMk b
    · exact heq ▸ ih
    · have hadj : (cycleGraph G F).Adj (F.connectedComponentMk a) (F.connectedComponentMk b) :=
        ⟨heq, a, rfl, b, rfl, hab⟩
      exact hadj.reachable.trans ih

omit [Fintype V] in
/-- The graph H of F-cycles is connected whenever the host is connected. -/
lemma cycleGraph_connected {G F : SimpleGraph V} (hG : G.Connected) :
    (cycleGraph G F).Connected := by
  let : Nonempty V := hG.nonempty
  refine ⟨?_⟩
  intro C C'
  obtain ⟨a, rfl⟩ := C.exists_rep
  obtain ⟨b, rfl⟩ := C'.exists_rep
  obtain ⟨P⟩ := hG a b
  exact cycleGraph_reachable_of_walk P

end Samc
