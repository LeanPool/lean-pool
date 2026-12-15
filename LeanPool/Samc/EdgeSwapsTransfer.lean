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

public import LeanPool.Samc.EdgeSwapsGapSets

/-! # Two-swap gap transfers between components -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- The two pictured swaps +bd-dc, +ab-bd transfer a gap between F-cycles.
Both ends of cd have degree two, as arranged by the paper's three-occupied-
edge preparation. The temporary connecting edge cancels exactly. -/
lemma transfer_gap_to_degree_two_edge {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {a b c d : V} (hab : F.Adj a b) (hcd : Γ.Adj c d)
    (hgap : ¬ Γ.Adj a b) (htransfer : TransferEdge G F b d)
    (hc2 : Γ.degree c = 2) (hd2 : Γ.degree d = 2) :
    ∃ Δ, TransferAt G F k Γ Δ a b c d ∧
      BySwaps G k Γ Δ ∧ IsState G k Δ ∧
      Δ.edgeSet = (Γ.edgeSet \ {s(c, d)}) ∪ {s(a, b)} ∧ Gap G Δ s(c, d) := by
  have hbdG := htransfer.1
  have hbdF : ¬ F.Adj b d := fun h => htransfer.2 (ConnectedComponent.sound h.reachable)
  have hbdΓ : ¬ Γ.Adj b d := fun h => hbdF (hsub h)
  have haEq : F.connectedComponentMk a = F.connectedComponentMk b :=
    ConnectedComponent.sound hab.reachable
  have hcEq : F.connectedComponentMk c = F.connectedComponentMk d :=
    ConnectedComponent.sound (hsub hcd).reachable
  have had : a ≠ d := by
    intro h
    exact htransfer.2 (haEq.symm.trans (congrArg F.connectedComponentMk h))
  have hac : a ≠ c := by
    intro h
    exact htransfer.2 (haEq.symm.trans ((congrArg F.connectedComponentMk h).trans hcEq))
  have habEnds := endpoints_of_factor_gap hF hΓ hsub hab hgap
  let Ξ := exchange Γ b d c
  have hs₁ : SwapAt G k Γ Ξ b d c :=
    swapAt_exchange hΓ habEnds.2 hbdG hbdΓ hcd.symm hc2
  have hdegrees := exchange_degrees Γ hbdG.ne hbdΓ hcd.symm
  have haΞ : Endpoint Ξ a := by
    change (exchange Γ b d c).degree a = 1
    rw [hdegrees.2.2.2 a hab.ne had hac]
    exact habEnds.1
  have hdΞ : Ξ.degree d = 2 := hdegrees.2.1.trans hd2
  have habΞ : ¬ Ξ.Adj a b := by
    rw [exchange_adj Γ hbdG.ne]
    simp [hgap, hab.ne, had]
  have hbdΞ : Ξ.Adj b d := by
    rw [exchange_adj Γ hbdG.ne]
    exact Or.inr rfl
  let Δ := exchange Ξ a b d
  have hs₂ : SwapAt G k Ξ Δ a b d :=
    swapAt_exchange hs₁.2.1 haΞ (hF.1 hab) habΞ hbdΞ hdΞ
  have hedges : Δ.edgeSet = (Γ.edgeSet \ {s(c, d)}) ∪ {s(a, b)} := by
    dsimp [Δ, Ξ]
    rw [exchange_edgeSet _ hab.ne, exchange_edgeSet _ hbdG.ne,
      show s(d, c) = s(c, d) from Sym2.eq_swap]
    ext e
    by_cases he : e = s(b, d)
    · subst e
      simp [show s(b, d) ∉ Γ.edgeSet from hbdΓ]
    · simp [he]
  have hΔsub : Δ ≤ F := by
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    rw [hedges]
    intro e he
    rcases he with he | he
    · exact SimpleGraph.edgeSet_mono hsub he.1
    · exact he ▸ hab
  have hΔgap : Gap G Δ s(c, d) := by
    refine ⟨hΓ.1 hcd, ?_⟩
    change s(c, d) ∉ Δ.edgeSet
    rw [hedges]
    simp [hac.symm, had.symm]
  have hreach : BySwaps G k Γ Δ :=
    (show BySwaps G k Γ Ξ from .single ⟨b, d, c, hs₁⟩).trans (.single ⟨a, b, d, hs₂⟩)
  refine ⟨Δ, ?_, hreach,
    hs₂.2.1, hedges, hΔgap⟩
  exact ⟨hsub, hΔsub, hab, hsub hcd, htransfer, ⟨hF.1 hab, hgap⟩, hcd,
    Ξ, hs₁, hs₂⟩

/-- A completed transfer ends with a gap set of the same size in the same F;
the intermediate graph is allowed to use the transfer edge outside F. -/
lemma transfer_preserves_gapSet {G F Γ Δ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) {a b c d : V} (h : TransferAt G F k Γ Δ a b c d) :
    ∃ D', IsGapSet G F k D' ∧ Δ = removeEdges F D' := by
  obtain ⟨_, hΔsub, _, _, _, _, _, Ξ, _, hs₂⟩ := h
  exact ⟨_, gapSet_of_state_le_factor hF hs₂.2.1 hΔsub⟩

end Samc
