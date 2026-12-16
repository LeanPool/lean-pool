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

public import LeanPool.Samc.EdgeSwapsStuck

/-! # Gap-set invariants of swaps within a two-factor -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- A 2-factor has one edge per vertex, by the degree-sum identity. -/
lemma factor_card_edges {G F : SimpleGraph V} (hF : IsTwoFactor G F) :
    F.edgeFinset.card = Fintype.card V := by
  have hs := F.sum_degrees_eq_twice_card_edges
  simp_rw [hF.2] at hs
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

/-- Slides confined to F never introduce an edge outside F. -/
lemma BySwapsWithin.le_factor {G F Γ Δ : SimpleGraph V} {k : ℕ}
    {E : Set (Sym2 V)} (h : BySwapsWithin G k E Γ Δ)
    (hE : E ⊆ F.edgeSet) (hsub : Γ ≤ F) : Δ ≤ F := by
  induction h with
  | refl => exact hsub
  | tail _ hs ih =>
    obtain ⟨x, y, z, hs, hxy, _⟩ := hs
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    rw [hs.2.2.2.2.2.2]
    intro e he
    rcases he with he | he
    · exact SimpleGraph.edgeSet_mono ih he.1
    · exact he ▸ hE hxy

/-- A state lying inside F has exactly k missing F-edges. This is the
gap-set invariant required by the approved conclusion of Lemma 2.7. -/
lemma gapSet_of_state_le_factor {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F) :
    IsGapSet G F k (F.edgeFinset \ Γ.edgeFinset) ∧
      Γ = removeEdges F (F.edgeFinset \ Γ.edgeFinset) := by
  have hs : Γ.edgeFinset ⊆ F.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hsub (SimpleGraph.mem_edgeFinset.mp he))
  have hcard : (F.edgeFinset \ Γ.edgeFinset).card = k := by
    rw [Finset.card_sdiff_of_subset hs, factor_card_edges hF]
    have hc := hΓ.card_edges_add
    omega
  have heq : removeEdges F (F.edgeFinset \ Γ.edgeFinset) = Γ := by
    ext a b
    simp only [removeEdges, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
      Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · exact fun h => not_not.mp (fun hn => h.2 ⟨h.1, hn⟩)
    · exact fun h => ⟨hsub h, fun hn => hn.2 h⟩
  refine ⟨⟨?_, hcard, heq.symm ▸ hΓ⟩, heq.symm⟩
  intro e he
  exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1

/-- Conclude with a genuine gap set after a sequence confined to F. This
applies to each use of transport on one F-cycle in Lemma 2.7. -/
lemma gapSet_after_factor_swaps {G F Γ Δ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    (h : BySwapsWithin G k F.edgeSet Γ Δ) :
    ∃ D', IsGapSet G F k D' ∧ Δ = removeEdges F D' := by
  exact ⟨_, gapSet_of_state_le_factor hF (h.bySwaps.isState hΓ) (h.le_factor Set.Subset.rfl hsub)⟩

end Samc
