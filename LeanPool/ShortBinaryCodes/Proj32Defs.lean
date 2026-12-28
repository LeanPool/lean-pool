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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

/-! Coordinate conventions for the twenty positions outside a chosen weight-twelve word. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Proj32

/-- The space of five-bit vectors. -/
abbrev Vec := Fin 5 → ZMod 2

/-- Adjoin a zero to a five-bit vector. -/
def pad (x : Vec) (i : Fin 6) : ZMod 2 :=
  if h : i.val < 5 then x ⟨i.val,h⟩ else 0

/-- Adjoin a parity check bit to obtain an even row of length six. -/
def evenRow (u : Vec) (i : Fin 6) : ZMod 2 :=
  if h : i.val < 5 then u ⟨i.val,h⟩ else ∑ j, u j

/-- Binary dot product on five-bit vectors. -/
def dot (u x : Vec) : ZMod 2 := ∑ j, u j * x j

/-- Low-order bit first. Even parity positions precede odd parity positions. -/
def model : Fin 20 → Vec :=
  ![![1,1,0,0,0],
    ![0,1,1,0,0],
    ![0,0,1,1,0],
    ![1,1,1,1,0],
    ![1,0,0,0,1],
    ![1,1,1,0,1],
    ![0,0,0,1,1],
    ![1,1,0,1,1],
    ![1,0,1,1,1],
    ![0,1,1,1,1],
    ![1,0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,1,0],
    ![1,1,0,1,0],
    ![1,0,1,1,0],
    ![0,0,0,0,1],
    ![1,0,1,0,1],
    ![0,1,1,0,1],
    ![0,1,0,1,1]]

end LeanPool.ShortBinaryCodes.General.Proj32
