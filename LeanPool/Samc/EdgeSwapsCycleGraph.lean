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

public import LeanPool.Samc.EdgeSwapsTransfer

/-! # The connected graph of two-factor components -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The global bound |V| > 2k supplies a degree-two vertex, and therefore an
unstuck F-cycle, exactly as used in the stuck-cycle case of Lemma 2.7. -/
lemma exists_unstuck_cycle {G F Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) (hroom : 2 * k < Fintype.card V) :
    ∃ C : F.ConnectedComponent, Unstuck G F k Γ C := by
  have hex : ∃ v, ¬ Endpoint Γ v := by
    by_contra! h
    have hc := hΓ.2.2
    simp only [Finset.filter_true_of_mem (fun v _ => h v), Finset.card_univ] at hc
    omega
  obtain ⟨v, hv⟩ := hex
  exact ⟨F.connectedComponentMk v, fun h => hv (h v rfl)⟩

/-- Positive k supplies an F-cycle with a gap, the endpoint of the path
in H used in the final case of Lemma 2.7. -/
lemma exists_gap_cycle {G F : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hF : IsTwoFactor G F) {D : Finset (Sym2 V)} (hD : IsGapSet G F k D) :
    ∃ C : F.ConnectedComponent, ∃ e, CycleEdge F C e ∧ Gap G (removeEdges F D) e := by
  have hpos : 0 < D.card := by rw [hD.2.1]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heF := hD.1 he
  induction e using Sym2.inductionOn with
  | _ a b =>
    refine ⟨F.connectedComponentMk a, s(a, b), cycleEdge_of_adj _ rfl heF, hF.1 heF, ?_⟩
    simp [Occupied, removeEdges, SimpleGraph.edgeSet_deleteEdges, he]

end Samc
