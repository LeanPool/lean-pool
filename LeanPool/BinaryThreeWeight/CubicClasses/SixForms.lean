/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.CubicClasses.Twist28

/-! Six ordered triples on a *common* split six-dimensional section.
The first slice has already been put in the form ref. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

/-- Two groups of three templates, indexed by the two possible sum profiles. -/
abbrev Template := Fin 3 ⊕ Fin 3

open scoped Classical in
/-- The middle section of a template in the common coordinates. -/
noncomputable def middle : Template → Plane → ℤ
  | .inl _ => first28
  | .inr _ => fun z => ref z.1 z.2

open scoped Classical in
/-- The final section of a template in the common coordinates. -/
noncomputable def lastSlice : Template → Plane → ℤ
  | .inl n => next28 n
  | .inr n => fun z => diag n z.1 z.2

theorem six_triples {q r : Plane → ℤ}
    (hq : IsQuad q) (sq : IsSign q) (hr : IsQuad r) (sr : IsSign r)
    (sums : (total q = -28 ∧ total r = -28) ∨ (total q = -36 ∧ total r = -20)) :
    ∃ (a b c d : Tri) (E : Change) (n : Template), keeps E ∧
      ∀ z, shifted q a b (E z)=middle n z ∧ shifted r c d (E z)=lastSlice n z := by
  rcases sums with ⟨x,y⟩|⟨x,y⟩
  · obtain ⟨a,b,c,d,E,n,k,w⟩ := two28 hq sq x hr sr y
    exact ⟨a,b,c,d,E,.inl n,k,w⟩
  obtain ⟨a,b,v⟩ := shape36 hq sq x
  obtain ⟨c,d,E,n,k,w⟩ := shape20 hr sr y
  exact ⟨a,b,c,d,E,.inr n,k,fun z => ⟨(v _).trans (k z),w z⟩⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Four
