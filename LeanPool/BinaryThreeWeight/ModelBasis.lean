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

public import LeanPool.BinaryThreeWeight.Uniform
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The nine image masks are 8, 4, 128, 32, 16, 256, 3, 1, 64 in this order. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

/-- Rearrange the nine coordinates into two triples and three binary coefficients. -/
def coords (v : V) : Nine :=
  (((v 3,v 2,v 7),(v 5,v 4,v 8)),v 1,v 0+v 1,v 6)

/-- The additive map reconstructing a vector from the grouped coordinates. -/
def toV : Nine →+ V where
  toFun z := ![z.2.2.1+z.2.1,z.2.1,z.1.1.2.1,z.1.1.1,z.1.2.2.1,z.1.2.1,z.2.2.2,z.1.1.2.2,z.1.2.2.2]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' := by
    intro x y
    funext i
    fin_cases i
    · change x.2.2.1+y.2.2.1+(x.2.1+y.2.1) = x.2.2.1+x.2.1+(y.2.2.1+y.2.1)
      ac_rfl
    all_goals rfl

theorem invert : Function.LeftInverse coords toV := by
  rintro ⟨⟨x,y⟩,i,j,k⟩
  change ((x,y),i,j+i+i,k) = _
  rw [add_assoc,show ∀ a : Slice.Bit, a+a=0 by decide,add_zero]

open scoped Classical in
/-- Sign equal to one at the zero triple and negative one elsewhere. -/
def centre (x : B3) : ℤ := if x = 0 then 1 else -1

open scoped Classical in
/-- The model sign written in grouped coordinates. -/
def std (t : Nine) : ℤ :=
  let x := t.1.1
  let y := t.1.2
  let f := centre x * centre y
  let m := f * (if leftBit x = 1 then leftBit y else -1)
  let n := f * (if rightBit x = 1 then rightBit y else -1)
  if t.2.1 = 0 then
    if t.2.2.1 = 0 then f * m * n * bitSign t.2.2.2 else m
  else if t.2.2.1 = 0 then -f else n

open scoped Classical in
theorem explicit (t : Nine) : standard t = std t := by
  have eq (x : B3) : pole x = centre x := by
    by_cases h : x = 0 <;> simp [pole,centre,h]
  simp only [standard,pattern,std,first,mixed,eq,neg_mul,neg_neg]

theorem compare : ∀ n : Fin 512, evaluate n.val (polynomials 0) = std (coords (bits n.val)) := by
  decide +kernel

open scoped Classical in
theorem canonical_model : Canonical model := by
  have bij : Function.Bijective toV :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨invert.injective,by
      simp only [Nine,Space,B3,Slice.Bit,Fintype.card_prod,ZMod.card,card]⟩
  have surj : Function.Surjective (fun i : Fin 512 => bits i.val) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr _).2
    refine ⟨?_,by rw [Fintype.card_fin,card]⟩
    intro i j h
    exact Fin.ext ((bits_number i).symm.trans ((congrArg number h).trans (bits_number j)))
  refine ⟨AddEquiv.ofBijective toV bij,fun t => ?_⟩
  change model (toV t) = _
  rw [explicit]
  have aux (v : V) : model v = std (coords v) := by
    obtain ⟨n,rfl⟩ := surj v
    change evaluate (number (bits n.val)) _ = _
    rw [bits_number]
    exact compare n
  rw [aux,invert]

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
