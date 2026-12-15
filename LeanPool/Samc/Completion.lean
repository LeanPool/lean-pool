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

public import LeanPool.Samc.CompletionConstruction

/-! # Completion of a maximal neighborhood to a two-factor with gaps -/

public section

namespace Samc

universe u

/-- Lemma 2.5 (`lem:completion`):
"Let Γ ∈ O_k(G), and suppose that N(Γ) is maximal. Then, Γ = F \ D,
where D is a set of k edges in T, and F is a 2-factor on G."

The removed edges belong to F as well as T. The state condition in IsGapSet
records the already assumed fact that Γ is a state, not a new hypothesis. -/
theorem lem_completion {V : Type u} [Fintype V]
    (G T : SimpleGraph V) (k : ℕ) (hsetup : StandingHypotheses G T k)
    (Γ : SimpleGraph V) (hΓ : IsState G k Γ)
    (hmax : IsMaximalNeighborhood G T k (neighborhood G T k Γ)) :
    ∃ (F : SimpleGraph V) (D : Finset (Sym2 V)),
      IsTwoFactor G F ∧ IsGapSet G F k D ∧
      (D : Set (Sym2 V)) ⊆ T.edgeSet ∧ Γ = removeEdges F D := by
  classical
  let B := completionGapGraph T Γ
  let F := Γ ⊔ B
  let D := B.edgeFinset
  have hF : IsTwoFactor G F := completion_factor hsetup.factor hΓ hsetup.long_cycles hmax
  have hcard : D.card = k := completionGapGraph_card hsetup.factor hΓ hsetup.long_cycles hmax
  have hremove : removeEdges F D = Γ := completion_remove T Γ
  have hDF : (D : Set (Sym2 V)) ⊆ F.edgeSet := by
    change (B.edgeFinset : Set (Sym2 V)) ⊆ (Γ ⊔ B).edgeSet
    rw [SimpleGraph.coe_edgeFinset]
    exact SimpleGraph.edgeSet_mono le_sup_right
  have hDT : (D : Set (Sym2 V)) ⊆ T.edgeSet := by
    change (B.edgeFinset : Set (Sym2 V)) ⊆ T.edgeSet
    rw [SimpleGraph.coe_edgeFinset]
    exact SimpleGraph.edgeSet_mono (show B ≤ T from fun _ _ h => h.1)
  exact ⟨F, D, hF, ⟨hDF, hcard, hremove.symm ▸ hΓ⟩, hDT, hremove.symm⟩

end Samc
