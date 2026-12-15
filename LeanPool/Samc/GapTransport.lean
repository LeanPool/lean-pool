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

public import LeanPool.Samc.GapTransportInduction

/-! # Gap transport along paths with a guarded endpoint -/

public section

namespace Samc

universe u

/-- Cantarella and Nelson, Lemma 2.6. A simple path starts at an endpoint along a gap
and ends at a vertex with an additional occupied guard edge. The guard edge may return
to the starting vertex. Only edges of the path may change during the swaps. -/
theorem gap_transport_general {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    {a b : V} (P : G.Walk a b) (hpath : P.IsPath)
    (e₀ eₙ : Sym2 V) (middle : List (Sym2 V))
    (hedges : P.edges = e₀ :: (middle ++ [eₙ]))
    (hgap : Gap G Γ e₀) (hendpoint : Endpoint Γ a)
    (hoccupied : Occupied Γ eₙ) (c : V) (hguard : Γ.Adj b c)
    (hguard_ne : s(b, c) ≠ eₙ)
    (hinterior : InteriorEdgesContained Γ P) :
    ∃ Γ' : SimpleGraph V, IsState G k Γ' ∧
      BySwapsWithin G k P.edgeSet Γ Γ' ∧ Occupied Γ' e₀ ∧ Gap G Γ' eₙ := by
  exact gap_transport_first_double_induction hΓ P hpath e₀ eₙ
    (by simp [hedges]) (by
      rw [hedges, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
      rfl) hgap.2 hendpoint hoccupied
    c hguard hguard_ne hinterior

/-- The simple-path specialization of Lemma 2.6. The occupied guard is the last edge
of the extended simple path. Removing that edge from the path gives the input to
`gap_transport_general`. -/
theorem lem_gap_transport {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    {a b : V} (P : G.Walk a b) (hpath : P.IsPath)
    (e₀ eₙ eNext : Sym2 V) (middle : List (Sym2 V))
    (hedges : P.edges = e₀ :: (middle ++ [eₙ, eNext]))
    (hgap : Gap G Γ e₀)
    (hendpoint : Endpoint Γ a)
    (hoccupied : Occupied Γ eₙ) (hnext : Occupied Γ eNext)
    (hinterior : InteriorEdgesContained Γ P) :
    ∃ Γ' : SimpleGraph V, IsState G k Γ' ∧
      BySwapsWithin G k P.edgeSet Γ Γ' ∧
      Occupied Γ' e₀ ∧ Gap G Γ' eₙ := by
  classical
  have hlast : P.edges.getLast? = some eNext := by
    rw [hedges, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have heNext : s(P.penultimate, b) = eNext := by
    simpa using List.getLast_of_getLast?_eq_some hlast
  have hguard : Γ.Adj P.penultimate b := by
    change Occupied Γ s(P.penultimate, b)
    rw [heNext]
    exact hnext
  have hGguard : G.Adj P.penultimate b := hΓ.1 hguard
  let Q := P.dropLast
  have hP : P = Q.append (SimpleGraph.Walk.nil.cons hGguard) := by
    simpa only [SimpleGraph.Walk.concat_eq_append] using
      (SimpleGraph.Walk.concat_dropLast hGguard).symm
  have hp : (Q.append (SimpleGraph.Walk.nil.cons hGguard)).IsPath := hP ▸ hpath
  have hQedges : Q.edges = e₀ :: (middle ++ [eₙ]) := by
    simp only [Q, SimpleGraph.Walk.edges_dropLast, hedges, ← List.cons_append]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    rfl
  have hguard_ne : s(P.penultimate, b) ≠ eₙ := by
    have hn := hpath.isTrail.edges_nodup
    rw [hedges] at hn
    have hpair : [eₙ, eNext].Nodup := hn.tail.of_append_right
    simpa [heNext, ne_comm] using hpair
  have hQinside : InteriorEdgesContained Γ Q :=
    (hP ▸ hinterior).append_left Q _ hp
  obtain ⟨Δ, hΔ, hreach, hfilled, htarget⟩ := gap_transport_general G k Γ hΓ Q
    hpath.dropLast e₀ eₙ middle hQedges hgap hendpoint hoccupied b hguard
    hguard_ne hQinside
  refine ⟨Δ, hΔ, hreach.mono ?_, hfilled, htarget⟩
  intro e he
  have he' : e ∈ (Q.append (SimpleGraph.Walk.nil.cons hGguard)).edgeSet := by
    rw [SimpleGraph.Walk.edgeSet_append]
    exact Or.inl he
  exact (congrArg (fun R => e ∈ R.edgeSet) hP).mpr he'

end Samc
