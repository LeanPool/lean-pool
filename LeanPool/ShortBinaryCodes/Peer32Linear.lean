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

public import LeanPool.ShortBinaryCodes.Peer32LinearChain

/-! The two parent stabilizers generate the full affine group on 32 positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
noncomputable section

open Linear

open scoped Classical in
private theorem saturation (G : Subgroup P) (h3 : isometries D3 ≤ G)
    (h5 : ∀ p ∈ isometries D5, matchPerm⁻¹ * p * matchPerm ∈ G) :
    Nat.card affine = 319979520 ∧ affine ≤ G := by
  let H := affine ⊓ G
  have h : H ≤ affine := inf_le_left
  have d : isometries D3 ≤ H := le_inf in_affine h3
  have r : R ∈ H := d stable3
  have s : mate ∈ H :=
    ⟨affine.mul_mem (affine.mul_mem (affine.inv_mem match_mem) (h r)) match_mem,
      h5 R stable5⟩
  have at16 := step H h 16 (route H r s 4) (by unfold Stage; decide +kernel) (last H)
  have at8 := step H h 8 (route H r s 3) (by unfold Stage; decide +kernel) at16
  have at4 := step H h 4 (route H r s 2) (by unfold Stage; decide +kernel) at8
  have at2 := step H h 2 (route H r s 1) (by unfold Stage; decide +kernel) at4
  have at1 := step H h 1 (route H r s 0) (by unfold Stage; decide +kernel) at2
  have full : Bound H 0 319979520 :=
    step H h 0 (origin H d) (by unfold Stage; decide +kernel) at1
  have vacuous (p : P) : ∀ x : I, x.val < 0 → p x = x :=
    fun _ lt => (Nat.not_lt_zero _ lt).elim
  have card : Nat.card (Flags 0) = Nat.card affine :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p => and_iff_left (vacuous p)))
  exact ⟨card.symm.trans full.1,fun p hp => (full.2 ⟨p,hp,vacuous p⟩).2⟩

theorem affine_size : Nat.card affine = 319979520 :=
  (saturation ⊤ le_top (fun _ _ => trivial)).1

open scoped Classical in
theorem affine_bound (G : Subgroup P) (h3 : isometries D3 ≤ G)
    (h5 : ∀ p ∈ isometries D5, matchPerm⁻¹ * p * matchPerm ∈ G) : affine ≤ G :=
  (saturation G h3 h5).2

end
end LeanPool.ShortBinaryCodes.General.Peer32
