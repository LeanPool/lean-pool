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

public import LeanPool.Samc.GapTransportAlternating

/-! # The first pair of occupied edges along a transport path -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Lemma 2.6's first doubly occupied position. Scan gap/occupied pairs
without making moves. Either the whole path alternates, or Q followed by uv
is the alternating prefix and the next edge of R is occupied. The overlap
edge uv will be the first edge of the shorter induction path. -/
lemma first_double_occupancy {G Γ : SimpleGraph V} {k : ℕ}
    (hΓ : IsState G k Γ) {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    (e₀ eₙ : Sym2 V) (hfirst : P.edges.head? = some e₀)
    (hlast : P.edges.getLast? = some eₙ) (hgap : ¬ Occupied Γ e₀)
    (ha : Endpoint Γ a) (hocc : Occupied Γ eₙ)
    (hinside : InteriorEdgesContained Γ P) :
    AlternatingGapPath G Γ P e₀ eₙ ∨
      ∃ (u v : V) (Q : G.Walk a u) (R : G.Walk v b) (huv : G.Adj u v),
        P = Q.append (R.cons huv) ∧
        AlternatingGapPath G Γ (Q.concat huv) e₀ s(u, v) ∧
        Γ.Adj v R.snd ∧ ¬ Q.Nil ∧ ¬ R.Nil := by
  cases P with
  | nil => simp at hfirst
  | @cons a x b hax P =>
    have he₀ : s(a, x) = e₀ := by simpa using hfirst
    subst e₀
    cases P with
    | nil =>
      have heₙ : s(a, b) = eₙ := by simpa using hlast
      exact (hgap (heₙ ▸ hocc)).elim
    | @cons x y b hxy P =>
      have hp₁ := (Walk.cons_isPath_iff hax _).mp hp |>.1
      have hp₂ := (Walk.cons_isPath_iff hxy _).mp hp₁ |>.1
      have hi₁ := hinside.tail hax _ hp
      have hi₂ := hi₁.tail hxy _ hp₁
      have hxyΓ := (endpoint_after_path_gap hΓ hax hxy P hp hinside hgap).1
      cases P with
      | nil =>
        have heₙ : s(x, b) = eₙ := by simpa using hlast
        subst eₙ
        exact Or.inl (.pair hax hxy ha hgap hxyΓ)
      | @cons y z b hyz P =>
        by_cases hyzΓ : Γ.Adj y z
        · exact Or.inr ⟨x, y, Walk.nil.cons hax, P.cons hyz, hxy, rfl,
            .pair hax hxy ha hgap hxyΓ, by simpa using hyzΓ,
            Walk.not_nil_cons, Walk.not_nil_cons⟩
        · have hy := (endpoint_before_path_gap hΓ hxy hyz P hp₁ hi₁ hyzΓ).2
          have hlast₂ : (P.cons hyz).edges.getLast? = some eₙ := by simpa using hlast
          rcases first_double_occupancy hΓ (P.cons hyz) hp₂ s(y, z) eₙ
              (by simp) hlast₂ hyzΓ hy hocc hi₂ with halt | hsplit
          · exact Or.inl (.prepend hax hxy _ halt ha hgap hxyΓ)
          · obtain ⟨u, v, Q, R, huv, hsplit, halt, hnext, hQ, hR⟩ := hsplit
            refine Or.inr ⟨u, v, (Q.cons hxy).cons hax, R, huv, ?_, ?_,
              hnext, Walk.not_nil_cons, hR⟩
            · simp only [Walk.cons_append, ← hsplit]
            · simpa only [Walk.concat_cons] using
                AlternatingGapPath.prepend hax hxy _ halt ha hgap hxyΓ
termination_by P.length

end Samc
