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

public import LeanPool.Samc.GapTransportPath

/-! # Gap transport along alternating paths -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- An alternating run e0,...,en, beginning with a gap and ending with an
occupied edge. Each gap's starting vertex is an endpoint. The path's
interior-edge hypothesis supplies those endpoint conditions in applications. -/
inductive AlternatingGapPath (G Γ : SimpleGraph V) :
    {a b : V} → G.Walk a b → Sym2 V → Sym2 V → Prop
  | pair {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
      (ha : Endpoint Γ a) (hgap : ¬ Γ.Adj a b) (hocc : Γ.Adj b c) :
      AlternatingGapPath G Γ ((Walk.nil.cons hbc).cons hab) s(a, b) s(b, c)
  | prepend {a b c z : V} {e₀ eₙ : Sym2 V} (hab : G.Adj a b) (hbc : G.Adj b c)
      (P : G.Walk c z) (hrest : AlternatingGapPath G Γ P e₀ eₙ)
      (ha : Endpoint Γ a) (hgap : ¬ Γ.Adj a b) (hocc : Γ.Adj b c) :
      AlternatingGapPath G Γ ((P.cons hbc).cons hab) s(a, b) eₙ

lemma AlternatingGapPath.first {G Γ : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {e₀ eₙ : Sym2 V} (h : AlternatingGapPath G Γ P e₀ eₙ) :
    e₀ = s(a, P.snd) := by cases h <;> rfl

lemma AlternatingGapPath.last_mem {G Γ : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {e₀ eₙ : Sym2 V} (h : AlternatingGapPath G Γ P e₀ eₙ) :
    eₙ ∈ P.edgeSet := by
  induction h with
  | pair => simp
  | prepend _ _ _ _ _ _ _ ih => simp only [Walk.edgeSet_cons]; exact Or.inr (Or.inr ih)

/-- The alternating case of Lemma 2.6, by exactly the backward sequence
+e(j-1)-ej for j=n,n-2,...,1. Recursing on the suffix performs the far slides
first; one final guarded slide fills the original e0. No bipartiteness is used. -/
lemma alternating_gap_transport {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a b : V} {P : G.Walk a b} {e₀ eₙ : Sym2 V}
    (halt : AlternatingGapPath G Γ P e₀ eₙ) (hp : P.IsPath)
    (d : V) (hguard : Γ.Adj b d) (hguard_ne : s(b, d) ≠ eₙ) :
    ∃ Δ, IsState G k Δ ∧ BySwapsWithin G k P.edgeSet Γ Δ ∧
      Occupied Δ e₀ ∧ Gap G Δ eₙ := by
  induction halt with
  | @pair a b c hab hbc ha hgap hocc =>
    have hbd : b ≠ d := by
      intro heq
      subst d
      exact hguard_ne Sym2.eq_swap
    simpa using gap_transport_two_edges hΓ ha hab hgap hocc hguard hbd
  | @prepend a b c z e₁ eₙ hab hbc P halt ha hgap hocc ih =>
    have hp' := (Walk.cons_isPath_iff hab _).mp hp
    have hp'' := (Walk.cons_isPath_iff hbc _).mp hp'.1
    have haP : a ∉ P.support := by intro h; exact hp'.2 (by simp [h])
    have hbP : b ∉ P.support := hp''.2
    obtain ⟨Δ, hΔ, hreach, hfirst, hlast⟩ := ih hp''.1 hguard hguard_ne
    have habOut : s(a, b) ∉ P.edgeSet := path_edge_not_incident P haP b
    have hbcOut : s(b, c) ∉ P.edgeSet := path_edge_not_incident P hbP c
    have haΔ : Endpoint Δ a := by
      change Δ.degree a = 1
      rw [hreach.degree_outside a (path_edge_not_incident P haP)]
      exact ha
    have hgapΔ : ¬ Δ.Adj a b := fun h => hgap ((hreach.occupied_outside habOut).mp h)
    have hoccΔ : Δ.Adj b c := (hreach.occupied_outside hbcOut).mpr hocc
    have hfirstΔ : Δ.Adj c P.snd := by
      rw [halt.first] at hfirst
      exact hfirst
    have hbd : b ≠ P.snd := by
      intro heq
      exact hbP (heq ▸ P.getVert_mem_support 1)
    obtain ⟨hs, hnew, _⟩ := guarded_slide hΔ haΔ hab hgapΔ hoccΔ hfirstΔ hbd
    have hstep : BySwapsWithin G k {s(a, b), s(b, c)} Δ (exchange Δ a b c) :=
      .single ⟨a, b, c, hs, by simp, by simp⟩
    have htargetOut : eₙ ∉ ({s(a, b), s(b, c)} : Set (Sym2 V)) := by
      intro he
      rcases he with he | he
      · exact habOut (he ▸ halt.last_mem)
      · exact hbcOut (he ▸ halt.last_mem)
    refine ⟨exchange Δ a b c, hs.2.1, ?_, hnew, hlast.1, ?_⟩
    · exact (hreach.mono (by intro e he; simp [he])).trans
        (hstep.mono (by
          intro e he
          simp only [Walk.edgeSet_cons]
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (Or.inl he)))
    · exact fun h => hlast.2 ((hstep.occupied_outside htargetOut).mp h)

end Samc
