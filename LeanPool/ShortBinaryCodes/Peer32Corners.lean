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

public import LeanPool.ShortBinaryCodes.Peer32Component
public import LeanPool.ShortBinaryCodes.Peer32First

/-! Exact intersection dimensions at the corners of a cross-type edge. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

variable {D E : Space 32}

open scoped Classical in
theorem full_flat (d : Core D = flat) (e : Core E = flat) :
    flat ⊆ ((D ⊓ E : Space 32) : Set W) := by
  intro w hw
  exact ⟨(show w ∈ Core D by rw [d]; exact hw).1,
    (show w ∈ Core E by rw [e]; exact hw).1⟩

open scoped Classical in
private theorem equal_if_six (T : Space 32) (h : flat ⊆ (T : Set W))
    (a : Module.finrank (ZMod 2) T ≤ 6) : (T : Set W) = flat := by
  have k : Nat.card T ≤ Nat.card flat := by
    rw [flat_size,Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card,ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) a
  let f : flat → T := fun x => ⟨x.val,h x.property⟩
  have inj : Function.Injective f := fun _ _ g => Subtype.ext (congrArg (fun z : T => z.val) g)
  have same := le_antisymm (Nat.card_le_card_of_injective f inj) k
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at same
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,same⟩).2
  refine Set.Subset.antisymm ?_ h
  intro w hw
  obtain ⟨x,g⟩ := onto ⟨w,hw⟩
  have z : x.val = w := congrArg (fun y : T => y.val) g
  exact z ▸ x.property

theorem standard_meet : ((D3 ⊓ D5 : Space 32) : Set W) = flat :=
  equal_if_six _ (full_flat (core_base (.inl rfl)) (core_base (.inr rfl))) standard_small

theorem left_meet : ((D3 ⊓ acted D3 matchPerm : Space 32) : Set W) = flat :=
  equal_if_six _ (full_flat (core_base (.inl rfl))
    ((core_to_affine (.inl rfl) (act D3 matchPerm)).mpr match_mem)) west_small

theorem right_meet : ((D5 ⊓ acted D5 matchPerm : Space 32) : Set W) = flat :=
  equal_if_six _ (full_flat (core_base (.inr rfl))
    ((core_to_affine (.inr rfl) (act D5 matchPerm)).mpr match_mem)) first_small

/-- A sum of three generator rows used to separate intersections. -/
private def extra := rows5 1 + rows5 6 + rows5 9

open scoped Classical in
private theorem has_extra : extra ∈ D5 ⊓ acted D3 matchPerm := by
  have a (i : Fin 11) : rows5 i ∈ D5 := Submodule.subset_span ⟨i,rfl⟩
  have b (i : Fin 11) : rows3 i ∈ D3 := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨D5.add_mem (D5.add_mem (a 1) (a 6)) (a 9),?_⟩
  have h : extra = pull matchPerm (rows3 1 + rows3 2 + rows3 5 + rows3 6 + rows3 9) :=
    funext (by decide +kernel)
  rw [h]
  exact (act D3 matchPerm _).mp
    (D3.add_mem (D3.add_mem (D3.add_mem (D3.add_mem (b 1) (b 2)) (b 5)) (b 6)) (b 9))

open scoped Classical in
theorem opposite_exact :
    Module.finrank (ZMod 2) (D5 ⊓ acted D3 matchPerm : Space 32) = 7 := by
  refine le_antisymm opposite_small ?_
  by_contra! k
  have e := equal_if_six _ (full_flat (core_base (.inr rfl))
    ((core_to_affine (.inl rfl) (act D3 matchPerm)).mpr match_mem))
    (Nat.le_of_lt_succ k)
  have t : extra ∈ flat := e ▸ has_extra
  exact (by decide +kernel :
    extra ((2 : Fin 32) ^^^ 8) ≠ extra 2 + extra 8 + extra 0) (t 2 8)

end
end LeanPool.ShortBinaryCodes.General.Peer32
