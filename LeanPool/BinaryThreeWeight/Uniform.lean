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

public import LeanPool.BinaryThreeWeight.FourthSide
public import LeanPool.BinaryThreeWeight.AxisBasis
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring

/-! Canonical coordinates without translations. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

/-- Nine binary coordinates grouped as three triples. -/
abbrev Nine := Space B3 B3
open scoped Classical in
/-- The sign pattern built from the first and second bit characters. -/
noncomputable def standard := pattern leftBit rightBit leftBit rightBit
/-- An additive coordinate change identifies `g` with the standard pattern. -/
def Canonical (g : V → ℤ) : Prop := ∃ e : Nine ≃+ V, ∀ z, g (e z) = standard z

variable {g : V → ℤ} {a b l : Frequency} {u : V}

theorem pole_map {X : Type} [AddCommGroup X] (f : B3 ≃+ X) (z : B3) :
    pole (f z) = pole z := by
  simp [pole]

open scoped Classical in
theorem Framed.canonical (h : Framed g u a b l) (s : Spectrum g) (d : PlaneData g u a b) :
    Canonical g := by
  obtain ⟨U,W,n,m,e,p,q,A,B,C,D,fr⟩ := h
  obtain ⟨E,he⟩ := fr.uniform s d n m
  obtain ⟨i,hi,ki⟩ := axes n (fun x => Subtype.ext (Subtype.ext (dbl _))) fr.chA fr.chC fr.sep.1
  obtain ⟨j,hj,kj⟩ := axes m (fun x => Subtype.ext (Subtype.ext (dbl _))) fr.chB fr.chD fr.sep.2
  let T : Nine ≃+ Space U W := (i.prodCongr j).prodCongr (AddEquiv.refl _)
  refine ⟨T.trans E,?_⟩
  rintro ⟨⟨x,y⟩,v⟩
  change g (E ((i x,j y),v)) = _
  rw [he]
  simp only [standard,pattern,first,mixed,pole_map,hi,hj,ki,kj]

theorem Canonical.equivalent {f : V → ℤ} (h : Canonical g) (k : Canonical f) :
    ∃ e : Change, ∀ x, g (e x) = f x := by
  obtain ⟨E,he⟩ := h
  obtain ⟨F,hf⟩ := k
  let T := F.symm.trans E
  let e : Change := { T with
    map_smul' := by
      intro c x
      rcases bit_cases c with rfl|rfl <;> simp }
  refine ⟨e,fun x => ?_⟩
  change g (E (F.symm x)) = _
  rw [he,← hf,F.apply_symm_apply]

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
