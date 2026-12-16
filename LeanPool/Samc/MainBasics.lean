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

public import LeanPool.Samc.MainGapSet
public import Mathlib.Order.Preorder.Finite

/-! # Existence of maximal neighborhoods and overlap of gap states -/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]

/-- Finitely many states give finitely many neighborhoods. Every state's
neighborhood is contained in a maximal one, under inclusion. -/
lemma exists_maximalNeighborhood_containing {G T Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) :
    ∃ N, IsMaximalNeighborhood G T k N ∧ neighborhood G T k Γ ⊆ N := by
  classical
  let S := neighborhood G T k '' stateSpace G k
  have hfinite : S.Finite := Set.toFinite _
  have hmem : neighborhood G T k Γ ∈ S := ⟨Γ, hΓ, rfl⟩
  obtain ⟨N, hsub, hN, hmax⟩ := hfinite.exists_le_maximal hmem
  refine ⟨N, ⟨?_, ?_⟩, hsub⟩
  · obtain ⟨Δ, hΔ, heq⟩ := hN
    exact ⟨Δ, hΔ, heq.symm⟩
  · intro Δ hΔ hsub'
    exact hmax (show neighborhood G T k Δ ∈ S from ⟨Δ, hΔ, rfl⟩) hsub'

/-- All states contained in T have the same overlap, |V| minus k. -/
lemma q_gapSet_eq {G T : SimpleGraph V} {k : ℕ} {D D' : Finset (Sym2 V)}
    (hD : IsGapSet G T k D) (hD' : IsGapSet G T k D') :
    q T (removeEdges T D) = q T (removeEdges T D') := by
  classical
  rw [q_eq_card_edges_of_le (show removeEdges T D ≤ T from T.deleteEdges_le D),
    q_eq_card_edges_of_le (show removeEdges T D' ≤ T from T.deleteEdges_le D')]
  have h := hD.2.2.card_edges_add
  have h' := hD'.2.2.card_edges_add
  omega

end Samc
