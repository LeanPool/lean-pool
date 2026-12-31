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

public import LeanPool.ShortBinaryCodes.Deep32Base
public import LeanPool.ShortBinaryCodes.Four32

/-! Binary quotient coordinates and three model hyperplanes. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open scoped Classical in
/-- The quotient by C has one binary dimension. Its values on the last ten
rows are t. Adding multiples of the first row does not change these values. -/
def Mark (r : Rows) (t : Point) (C : Space 32) : Prop :=
  Module.finrank B C = 10 ∧ ones ∈ C ∧
    ∃ v : W, ∀ i : Fin 10, r i.succ + t i • v ∈ C

open scoped Classical in
/-- Replace a pivot by the constant and eliminate the quotient coordinate. -/
def axis (r : Rows) (t : Point) (k : Fin 10) : Rows :=
  Fin.cons 0 (fun i : Fin 10 => if i = k then ones else r i.succ + t i • r k.succ)

/-- The subspace spanned by the rows after eliminating the pivot coordinate. -/
def cut (r : Rows) (t : Point) (k : Fin 10) : Space 32 := shifted (axis r t k) 0

/-- The first standard basis vector in the first five-coordinate block. -/
def first : Point := ![1,0,0,0,0,0,0,0,0,0]
/-- The first standard basis vector in the second five-coordinate block. -/
def second : Point := ![0,0,0,0,0,1,0,0,0,0]
/-- The sum of the distinguished vectors of the two blocks. -/
def together : Point := ![1,0,0,0,0,1,0,0,0,0]

/-- Five candidate hyperplanes containing the all-ones word. -/
def model : Fin 5 → Space 32 :=
  ![cut rows3 first 0, cut rows3 together 0, cut rows5 first 0,
    cut rows5 together 0, cut rows3 second 5]

/-- Upper bounds on the automorphism orders of the five model hyperplanes. -/
def limits : Fin 5 → ℕ := ![10,20,10,20,160]

end
end LeanPool.ShortBinaryCodes.General.Hyper32
