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

public import LeanPool.ShortBinaryCodes.Sieve32Bound
public import LeanPool.ShortBinaryCodes.Radius31

/-! The two highest distance layers of every optimal length-31 code. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open Distance31 Pad31 Mass32
open Class32 (cancelFun)

variable {C : Space 31} (hd : Distance31.far C) (hk : Module.finrank B C = 10)

include hd hk in
theorem last_pair (y : Distance31.Word) :
    (∀ x : C, 10 ≤ wt (x.val + y)) ↔ ∃ x : C, wt (x.val + anti y) ≤ 1 := by
  let z := padWord (anti y) + ones
  have hw := (allowed_pad C).mpr (Base31.forced C hd hk)
  have hi : z (Fin.last 31) = 1 := by simp only [z,Pi.add_apply,pad_last,zero_add,ones]
  have eq (x : C) : wt ((padEquiv C x).val + z) = wt (x.val+y) + 1 := by
    rw [padEquiv_val]
    unfold z
    rw [← add_assoc,← map_add]
    have a := wt_flip (padWord (x.val+anti y))
    rw [weight_pad] at a
    have b := add_anti x.val y
    omega
  have anti_eq (x : C) : wt ((padEquiv C x).val + (z+ones)) = wt (x.val+anti y) := by
    unfold z
    rw [padEquiv_val,add_assoc _ ones,cancelFun,add_zero,← map_add,weight_pad]
  have p := bound _ hw ((finrank_pad C).trans hk) _ (zero_last C) _ hi
  rw [Deep32.dist_ge] at p
  constructor
  · intro h
    have a := p.mp (by
      intro u
      obtain ⟨x,rfl⟩ := (padEquiv C).surjective u
      rw [eq]
      exact Nat.succ_le_succ (h x))
    obtain ⟨u,b⟩ := nearest (pad C) (z+ones)
    obtain ⟨x,rfl⟩ := (padEquiv C).surjective u
    rw [anti_eq] at b
    exact ⟨x,b.le.trans a⟩
  · rintro ⟨x,h⟩ u
    rw [← anti_eq] at h
    have a := p.mpr ((distance_le _ _ _).trans h) (padEquiv C u)
    rw [eq] at a
    omega

/-- The word has distance exactly ten from the length-31 code. -/
def Ten (C : Space 31) (y : Distance31.Word) :=
  (∀ x : C, 10 ≤ wt (x.val+y)) ∧ ∃ x : C, wt (x.val+y) = 10

open scoped Classical in
/-- The length-31 unit vector at position i. -/
def single31 (i : Fin 31) : Distance31.Word := fun j => if j = i then 1 else 0

theorem weight_singleton (i : Fin 31) : wt (single31 i) = 1 := by
  have eq : Base31.inside (single31 i) = {i} := by
    ext j
    simp [Base31.inside,single31]
  rw [← Base31.size_inside,eq,card_singleton]

open scoped Classical in
theorem wt_eq_one (x : Distance31.Word) : wt x = 1 ↔ ∃ i, x = single31 i := by
  refine ⟨fun h => ?_,by rintro ⟨i,rfl⟩; exact weight_singleton i⟩
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (Base31.inside x).card = 1 from h)
  refine ⟨i,?_⟩
  funext j
  have t : x j ≠ 0 ↔ j = i := by
    simpa only [Base31.inside,mem_filter,mem_univ,true_and,mem_singleton] using
      (show j ∈ Base31.inside x ↔ j ∈ ({i} : Finset _) by rw [hi])
  rcases Class32.bit (x j) with b|b <;> simp_all [single31]

open scoped Classical in
theorem small (x y : Distance31.Word) : wt (x + y) ≤ wt x + wt y := by
  simp only [wt,card_filter,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum (fun i _ => (by decide : ∀ a b : ZMod 2,
    (if a+b ≠ 0 then (1:ℕ) else 0) ≤ (if a ≠ 0 then 1 else 0) +
      (if b ≠ 0 then 1 else 0)) (x i) (y i))

include hd hk in
open scoped Classical in
theorem ten_iff (y : Distance31.Word) : Ten C y ↔ ∃ x : C, wt (x.val + anti y) = 1 := by
  constructor
  · rintro ⟨a,b,hb⟩
    obtain ⟨x,t⟩ := (last_pair hd hk y).mp a
    refine ⟨x,?_⟩
    by_contra! ne
    have z : x.val + anti y = 0 := by
      funext i
      by_contra bad
      have p : 0 < (Base31.inside (x.val+anti y)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
      rw [Base31.size_inside] at p
      omega
    have u : x.val = anti y := funext fun i => (Class32.sumzero _ _).mp (congrFun z i)
    have := (deepest_iff hd hk y).mpr (u ▸ x.property) b
    omega
  · rintro ⟨x,t⟩
    have a := (last_pair hd hk y).mpr ⟨x,t.le⟩
    refine ⟨a,?_⟩
    by_contra! no
    have n := (deepest_iff hd hk y).mp (fun z => by have := a z; have := no z; omega)
    have m : x.val+anti y ∈ C := C.add_mem x.property n
    have h := hd ⟨_,m⟩ (fun e => by
      have r : x.val+anti y = 0 := congrArg (fun v : C => v.val) e
      rw [r] at t
      simp [wt] at t)
    change 12 ≤ wt (x.val+anti y) at h
    omega

end
end LeanPool.ShortBinaryCodes.General.Sieve32
