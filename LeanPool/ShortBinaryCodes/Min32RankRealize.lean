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

public import LeanPool.ShortBinaryCodes.Min32RankTest
import all LeanPool.ShortBinaryCodes.Min31Witness

/-! A checked table gives an actual subcode of any equivalent code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test

open Min31.Witness (rangeCode)

open scoped Classical in
private theorem dim_range {α : Type} (f : α → Output) (s : α)
    (add : ∀ x y, ∃ z, f z = f x + f y) (inj : Function.Injective f)
    (k : ℕ) (card : Nat.card α = 2 ^ k) :
    Module.finrank B (rangeCode f s add) = k := by
  let e : α ≃ rangeCode f s add := Equiv.ofInjective f inj
  have se : Nat.card (rangeCode f s add) =
      2^Module.finrank B (rangeCode f s add) := by
    rw [Module.natCard_eq_pow_finrank (K := B), Nat.card_eq_fintype_card (α := B), ZMod.card]
  rw [← Nat.card_congr e, card] at se
  exact Nat.pow_right_injective (a := 2) (by decide) se.symm

open scoped Classical in
theorem upper {R : Space 32} {t : Bool} {v u w : ℕ} (h : Checked R t v u w)
    {C : Space 32} (equiv : Equivalent R C) :
    ∃ D : Space 32, D ≤ C ∧ Module.finrank B D = (if t then 7 else 6) ∧
      lowRank D ≤ (if t then 6 else 4) := by
  obtain ⟨p,hp⟩ := equiv
  let g (a : Slot) := pull p (digits (mask v u w a))
  have ht (a : Slot) : wt (g a) = pop (mask v u w a) :=
    (pull_weight p _).trans (pop_eq _).symm
  have sum (a b : Slot) : g (merge a b) = g a + g b := by
    unfold g
    rw [mixed _ _ _ h.add, map_add]
  have unique (a b : Slot) (ha : active t a = true) (hb : active t b = true)
      (eq : g a = g b) : a = b := by
    apply collapse
    apply h.zero _ (active_add ha hb)
    rw [← ht,sum,eq,Class32.cancelFun]
    simp [wt]
  let f (a : All t) := g a.val
  let d (a : Core t) := g a.val
  have f_add (a b : All t) : ∃ c, f c = f a + f b :=
    ⟨⟨merge a.val b.val,active_add a.property b.property⟩,sum a.val b.val⟩
  have d_add (a b : Core t) : ∃ c, d c = d a + d b :=
    ⟨⟨merge a.val b.val,small_add a.property b.property⟩,sum a.val b.val⟩
  have af : Function.Injective f := fun a b h =>
    Subtype.ext (unique _ _ a.property b.property h)
  have ad : Function.Injective d := fun a b h =>
    Subtype.ext (unique _ _ (core_part a.property) (core_part b.property) h)
  let z : Slot := (false,false,0)
  let fz : All t := ⟨z,by cases t <;> rfl⟩
  let dz : Core t := ⟨z,by cases t <;> rfl⟩
  let D := rangeCode f fz f_add
  let H := rangeCode d dz d_add
  have rd : Module.finrank B D = if t then 7 else 6 :=
    dim_range f fz f_add af _ (all_card t)
  have rh : Module.finrank B H = if t then 6 else 4 :=
    dim_range d dz d_add ad _ (small_card t)
  refine ⟨D, ?_, rd, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (hp _).mp (h.inside a.val)
  · have sub : Submodule.span B {x | x ∈ D ∧ wt x = 12} ≤ H := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,rfl⟩,hw⟩
      have e : pop (mask v u w a.val) = 12 := (ht _).symm.trans hw
      exact ⟨⟨a.val,h.low _ a.property e⟩,rfl⟩
    exact le_trans (Submodule.finrank_mono sub) (le_of_eq rh)

end Test

end
end LeanPool.ShortBinaryCodes.General.Min32
