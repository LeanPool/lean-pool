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

public import LeanPool.Samc.FIsTBasics
public import LeanPool.Samc.EdgeSwaps

/-! # Identification of a completed factor with the reference factor -/

public section

namespace Samc

universe u

/-- Lemma 2.8 (`lem:F-is-T`):
"Let Γ = F \ D be a 2-factor with k edges D ⊆ T removed.
If N(Γ) is maximal, then F = T."

F is the 2-factor; Γ is the state obtained by deletion. F is not assumed
to satisfy the length bound imposed on the reference factor T. -/
theorem lem_F_is_T {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (F : SimpleGraph V) (hfactor : IsTwoFactor G F)
    (D : Finset (Sym2 V)) (hD : IsGapSet G F k D)
    (hDT : (D : Set (Sym2 V)) ⊆ T.edgeSet)
    (Γ : SimpleGraph V) (hΓ : Γ = removeEdges F D)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    F = T := by
  classical
  by_contra hne
  obtain ⟨f, hfF, hfT⟩ := hfactor.exists_edge_not_mem hsetup.factor hne
  have hfD : f ∉ D := fun hf => hfT (hDT hf)
  have hfΓ : Occupied Γ f := by
    rw [hΓ]
    simpa only [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Finset.mem_coe] using And.intro hfF hfD
  obtain ⟨D', hD', hfD', hpath⟩ :=
    lem_edge_swaps G F k hsetup.positive hsetup.connected hsetup.bipartite
      hfactor hsetup.room D hD Γ hΓ f hfΓ
  have himprove := q_improves_of_red_gap hD hD' hDT hfD' hfT
  rw [← hΓ] at hpath himprove
  have hbound := overlap_le_of_maximal (hΓ.symm ▸ hD.2.2) hmax hpath
  omega

end Samc
