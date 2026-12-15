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

/-! # Swap invariants outside a prescribed edge set -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Forgetting the restriction on the edges used leaves a SAMC sequence. -/
lemma BySwapsWithin.bySwaps {G Γ Δ : SimpleGraph V} {k : ℕ} {E : Set (Sym2 V)}
    (h : BySwapsWithin G k E Γ Δ) : BySwaps G k Γ Δ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨x, y, z, hs, _, _⟩ := hs
    exact ih.tail ⟨x, y, z, hs⟩

/-- A sequence restricted to a subpath is also restricted to the whole path. -/
lemma BySwapsWithin.mono {G Γ Δ : SimpleGraph V} {k : ℕ} {E E' : Set (Sym2 V)}
    (h : BySwapsWithin G k E Γ Δ) (hE : E ⊆ E') : BySwapsWithin G k E' Γ Δ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨x, y, z, hs, hxy, hyz⟩ := hs
    exact ih.tail ⟨x, y, z, hs, hE hxy, hE hyz⟩

/-- A restricted swap leaves every edge outside its permitted set unchanged. -/
lemma SwapWithin.occupied_outside {G Γ Δ : SimpleGraph V} {k : ℕ} {E : Set (Sym2 V)}
    (h : SwapWithin G k E Γ Δ) {e : Sym2 V} (he : e ∉ E) :
    Occupied Δ e ↔ Occupied Γ e := by
  obtain ⟨x, y, z, hs, hxy, hyz⟩ := h
  have hnew : e ≠ s(x, y) := fun h => he (h ▸ hxy)
  have hold : e ≠ s(y, z) := fun h => he (h ▸ hyz)
  unfold Occupied
  rw [hs.2.2.2.2.2.2]
  simp [hnew, hold]

/-- The paper's claim that only gaps on the path have shifted, also for
concatenated sequences of slides. -/
lemma BySwapsWithin.occupied_outside {G Γ Δ : SimpleGraph V} {k : ℕ}
    {E : Set (Sym2 V)} (h : BySwapsWithin G k E Γ Δ)
    {e : Sym2 V} (he : e ∉ E) : Occupied Δ e ↔ Occupied Γ e := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (hs.occupied_outside he).trans ih

/-- Vertices not incident to a changed edge retain their degree. -/
lemma BySwapsWithin.degree_outside {G Γ Δ : SimpleGraph V} {k : ℕ}
    {E : Set (Sym2 V)} (h : BySwapsWithin G k E Γ Δ)
    (v : V) (hv : ∀ w, s(v, w) ∉ E) : Δ.degree v = Γ.degree v := by
  rw [← card_countedNeighbors, ← card_countedNeighbors]
  congr 1
  ext w
  simp only [mem_countedNeighbors]
  exact h.occupied_outside (hv w)

/-- Two distinct occupied neighbors force degree two in a state. This is
the local justification for each slide, including a closing guard edge. -/
lemma IsState.degree_two_of_neighbors {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {v w z : V} (hvw : Γ.Adj v w) (hvz : Γ.Adj v z)
    (hwz : w ≠ z) : Γ.degree v = 2 := by
  rcases hΓ.2.1 v with h | h
  · exact (hwz (Endpoint.unique_neighbor h hvw hvz)).elim
  · exact h

/-- The elementary slide +ab-bc with occupied guard cd. No parity argument
is used; d may equal a in the closed three-cycle case. -/
lemma guarded_slide {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ)
    {a b c d : V} (ha : Endpoint Γ a) (hab : G.Adj a b)
    (hgap : ¬ Γ.Adj a b) (hbc : Γ.Adj b c) (hcd : Γ.Adj c d) (hbd : b ≠ d) :
    SwapAt G k Γ (exchange Γ a b c) a b c ∧
      Occupied (exchange Γ a b c) s(a, b) ∧ Gap G (exchange Γ a b c) s(b, c) := by
  have hc2 := hΓ.degree_two_of_neighbors hbc.symm hcd hbd
  refine ⟨swapAt_exchange hΓ ha hab hgap hbc hc2, ?_, ?_⟩
  · change s(a, b) ∈ (exchange Γ a b c).edgeSet
    rw [exchange_edgeSet Γ hab.ne]
    exact Or.inr rfl
  · refine ⟨hΓ.1 hbc, ?_⟩
    have hne : s(b, c) ≠ s(a, b) := by
      intro heq
      have he : s(a, b) ∈ Γ.edgeSet := heq ▸ hbc
      exact hgap he
    change s(b, c) ∉ (exchange Γ a b c).edgeSet
    rw [exchange_edgeSet Γ hab.ne]
    simp [hne]

/-- The shortest transport case, on two path edges, touches exactly those
edges and leaves the occupied guard untouched. -/
lemma gap_transport_two_edges {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ)
    {a b c d : V} (ha : Endpoint Γ a) (hab : G.Adj a b)
    (hgap : ¬ Γ.Adj a b) (hbc : Γ.Adj b c) (hcd : Γ.Adj c d) (hbd : b ≠ d) :
    ∃ Δ, IsState G k Δ ∧ BySwapsWithin G k {s(a, b), s(b, c)} Γ Δ ∧
      Occupied Δ s(a, b) ∧ Gap G Δ s(b, c) := by
  obtain ⟨hs, hnew, hold⟩ := guarded_slide hΓ ha hab hgap hbc hcd hbd
  exact ⟨exchange Γ a b c, hs.2.1,
    .single ⟨a, b, c, hs, by simp, by simp⟩, hnew, hold⟩

/-- On the four distinct vertices of the paper's illustrated path, the
guarded move is a slide in the agreed SlideAt definition. -/
lemma slideAt_exchange {G Γ : SimpleGraph V} {k : ℕ} (hΓ : IsState G k Γ)
    {a b c d : V} (hdistinct : [a, b, c, d].Nodup)
    (ha : Endpoint Γ a) (hab : G.Adj a b) (hgap : ¬ Γ.Adj a b)
    (hbc : Γ.Adj b c) (hcd : Γ.Adj c d) :
    SlideAt G k Γ (exchange Γ a b c) a b c d := by
  have hbd : b ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      List.nodup_nil, not_or, not_false_eq_true, and_true] at hdistinct
    exact hdistinct.2.1.2
  exact ⟨hdistinct, (guarded_slide hΓ ha hab hgap hbc hcd hbd).1, hcd⟩

end Samc
