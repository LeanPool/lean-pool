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

public import LeanPool.Samc.GapStatesCanonical

/-! # Connectivity of the states obtained from a fixed two-factor -/

public section

namespace Samc

universe u

/-- Lemma 2.9 (`lem:gap-states-connected`):
"Any two states T \ D, T \ D' are connected by a sequence of swaps."

Both deleted sets have k T-edges and both resulting graphs are states.
The word "states" is essential: cardinality k alone does not ensure this.
Swaps may leave T and intermediate overlaps are unrestricted. -/
theorem lem_gap_states_connected {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (D D' : Finset (Sym2 V)) (hD : IsGapSet G T k D) (hD' : IsGapSet G T k D') :
    BySwaps G k (removeEdges T D) (removeEdges T D') := by
  classical
  obtain ⟨C, x, hx, haccess⟩ : ∃ (C : T.ConnectedComponent) (x : V),
      x ∈ C.supp ∧ GapStates.LeafAccess (G := G) C x := by
    rcases subsingleton_or_nontrivial T.ConnectedComponent with hsingle | hmany
    · let := hsingle
      obtain ⟨x⟩ := hsetup.connected.nonempty
      refine ⟨T.connectedComponentMk x, x, rfl, Or.inl ?_⟩
      intro v
      exact Subsingleton.elim _ _
    · let := hmany
      obtain ⟨C, x, y, hx, hy, hxy, hconn⟩ :=
        GapStates.exists_leaf_with_transfer hsetup.connected hsetup.factor.1
      exact ⟨C, x, hx, Or.inr ⟨y, hy, hxy, hconn⟩⟩
  obtain ⟨O⟩ := GapStates.exists_cycle_order hsetup.factor hsetup.bipartite C x hx
  obtain ⟨_, hto⟩ := GapStates.reach_canonical hsetup D hD O haccess
  obtain ⟨_, hto'⟩ := GapStates.reach_canonical hsetup D' hD' O haccess
  exact hto.trans hto'.reverse

end Samc
