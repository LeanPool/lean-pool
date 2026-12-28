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

public import LeanPool.ShortBinaryCodes.Peer32LinearShears

/-! Orbit witnesses for the pointwise stabilizers of the initial coordinate spans. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
noncomputable section

namespace Linear

open scoped Classical in
/-- Above each step the pivot can move to every point not fixed at that step. -/
def Ready (H : Subgroup P) (a : I) : Prop :=
  ∀ z : I, a ≤ z → ∃ q : P, q ∈ H ∧ (∀ x : I, x < a → q x = x) ∧ q a = z

open scoped Classical in
theorem origin (H : Subgroup P) (h3 : isometries D3 ≤ H) : Ready H 0 := by
  intro z _
  have ex : ∃ y : I, z ≠ y := by
    by_cases h : z = 0
    · exact ⟨1,by rw [h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨y,ne⟩ := ex
  obtain ⟨q,hq,h,_⟩ := images_pair D3 (.inl rfl) z y ne
  exact ⟨q,h3 hq,fun x hx => ((not_lt.mpr (Fin.zero_le x)) hx).elim,h⟩

/-- Coordinate with a single bit at position `i`. -/
def pivot (i : Fin 5) : I := 2 ^ i.val

open scoped Classical in
/-- Index of the most significant bit, with value zero for the zero vector. -/
private def highest (z : I) : Fin 5 :=
  if z < 2 then 0 else if z < 4 then 1 else if z < 8 then 2 else if z < 16 then 3 else 4

open scoped Classical in
/-- The elementary shear from bit `i` to bit `j` selected by the mask `m`. -/
private def piece (m : I) (i j : Fin 5) : P :=
  if m.val.testBit j.val then shear i j else 1

/-- Product of the five possible shears controlled by the same bit. -/
private def changeBits (m : I) (i : Fin 5) : P :=
  piece m i 0 * piece m i 1 * piece m i 2 * piece m i 3 * piece m i 4

/-- Make the top bit of the target active, then use that bit to correct the others. -/
private def leap (i : Fin 5) (z : I) : P :=
  let j := highest z
  changeBits (z ^^^ shear i j (pivot i)) j * shear i j

open scoped Classical in
private theorem leap_mem (H : Subgroup P) (r : R ∈ H) (s : mate ∈ H) (i : Fin 5) (z : I) :
    leap i z ∈ H := by
  have each (m : I) (a b : Fin 5) : piece m a b ∈ H := by
    unfold piece
    split
    · exact elementary H r s a b
    · exact H.one_mem
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (each _ _ 0)
    (each _ _ 1)) (each _ _ 2)) (each _ _ 3)) (each _ _ 4)) (elementary H r s i _)

private theorem shear_lower :
    ∀ i j : Fin 5, ∀ x : I, x < pivot i → shear i j x = x := by
  decide +kernel

private theorem pieces_lower (m : I) (i : Fin 5) (x : I) (hx : x < pivot i) :
    changeBits m i x = x := by
  have each (j : Fin 5) : piece m i j x = x := by
    unfold piece
    split
    · exact shear_lower i j x hx
    · rfl
  simp only [changeBits,Equiv.Perm.mul_apply,each]

private theorem leap_at :
    ∀ i : Fin 5, ∀ z : I, pivot i ≤ z → leap i z (pivot i) = z := by
  decide +kernel

open scoped Classical in
theorem route (H : Subgroup P) (r : R ∈ H) (s : mate ∈ H) (i : Fin 5) :
    Ready H (pivot i) := by
  intro z hz
  have h : pivot i ≤ pivot (highest z) :=
    (by decide +kernel : ∀ a : Fin 5, ∀ y : I, pivot a ≤ y → pivot a ≤ pivot (highest y)) i z hz
  refine ⟨leap i z,leap_mem H r s i z,?_,leap_at i z hz⟩
  intro x hx
  simp only [leap,Equiv.Perm.mul_apply,shear_lower i (highest z) x hx,
    pieces_lower _ (highest z) x (hx.trans_le h)]

end Linear

end
end LeanPool.ShortBinaryCodes.General.Peer32
