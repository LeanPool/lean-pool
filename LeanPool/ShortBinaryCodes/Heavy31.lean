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

public import LeanPool.ShortBinaryCodes.Heavy31Core

/-! For a fixed word of weight 14, the existence of a lift of the all-ones
residual word gives a decomposition as the sum of two words with weight sum
48. Count the decompositions into two words of weight 24 separately. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset
noncomputable section
variable {C : Space 31}

/-- Each word of weight fourteen splits into two codewords whose weights sum to 48. -/
def decomposed (C : Space 31) :=
  ∀ x : C, wt x.val = 14 → ∃ y : C, wt y.val + wt (y+x).val = 48

/-- A word of weight fourteen that is the sum of two words of weight 24. -/
def light (x : C) := wt x.val = 14 ∧
  ∃ y : C, wt y.val = 24 ∧ wt (y+x).val = 24

open scoped Classical in
theorem pair_bound (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    {x y : C} (h : x ≠ y) : wt x.val + wt y.val ≤ 50 := by
  have a := hd _ (sum_ne h)
  have b := wt_self_add x.val y.val
  change wt x.val + wt y.val + wt (x+y).val ≤ 2*31 at b
  omega

open scoped Classical in
private theorem covers_of_max (x y : C)
    (h : wt x.val + wt y.val + wt (y + x).val = 62) : covers x y := by
  intro i hi he
  have e : (missed x.val).filter (fun j => y.val j ≠ 0) ⊂ missed x.val := by
    refine ⟨filter_subset _ _,?_⟩
    intro hs
    exact (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,hi⟩))).2 he
  have a := card_lt_card e
  have b := paired x y
  have c := size_missed x.val
  omega

variable (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val) (he : ∀ x : C, 2 ∣ wt x.val)
  (hdec : decomposed C)
  (a : C) (ha : 26 ≤ wt a.val)

open scoped Classical in
include hd he hdec ha in
theorem classify14 (x : C) (hx : wt x.val = 14) :
    covers a x ∨ (light x ∧ wt a.val = 26) := by
  have large (u : C) (hu : 26 ≤ wt u.val) : u = a := by
    by_contra h
    have := pair_bound hd h
    omega
  obtain ⟨y,hy⟩ := hdec x hx
  have cs (u : C) (h : wt u.val + wt (u+x).val = 48) (hu : 26 ≤ wt u.val) :
      covers a x := by
    rw [← large u hu]
    apply covers_of_max
    rw [show x+u = u+x by exact add_comm _ _]
    omega
  by_cases p : 26 ≤ wt y.val
  · exact Or.inl (cs y hy p)
  by_cases q : 26 ≤ wt (y+x).val
  · exact Or.inl (cs (y+x) (by rw [twice,add_comm]; exact hy) q)
  have l := he y
  have r := he (y+x)
  have z : wt y.val = 24 := by omega
  have t := pair_bound hd (x := y) (y := a) (by intro e; rw [e] at z; omega)
  exact Or.inr ⟨⟨hx,y,z,by omega⟩,by omega⟩

open scoped Classical in
include hd he hdec ha in
theorem hit_missing (x : C) (hx : wt x.val = 14) (hs : x ∈ short a) : light x := by
  rcases classify14 hd he hdec a ha x hx with h|h
  · have w := coverage a x h
    have t := paired_short a x hs
    have r := he a
    omega
  exact h.1

variable [Fintype C] (hk : Module.finrank (ZMod 2) C = 10)

open scoped Classical in
include hd he hdec hk in
theorem no26 (hpair : (univ.filter (light (C := C))).card ≤ 7)
    (h26 : wt a.val = 26) : False := by
  let _ : Fintype (short a) := Fintype.ofFinite _
  let L := univ.filter (light (C := C))
  let U : Finset C := {0,a} ∪ (L ∪ L.image (· + a))
  have lu : U.card ≤ 16 := by
    have p : ({0,a} : Finset C).card ≤ 2 := card_le_two
    have q : (L ∪ L.image (· + a)).card ≤ 14 := by
      have b : (L.image (· + a)).card ≤ L.card := card_image_le
      have c := card_union_le L (L.image (· + a))
      have e : L.card ≤ 7 := hpair
      omega
    exact (card_union_le _ _).trans (Nat.add_le_add p q)
  have mem (x : short a) : x.val ∈ U := by
    by_cases p : x.val = 0
    · exact mem_union_left _ (by simp [p])
    by_cases q : x.val = a
    · exact mem_union_left _ (by simp [q])
    have b := hd _ p
    have c := hd _ (sum_ne q)
    have f := paired_short a x.val x.property
    have h := he x.val
    refine mem_union_right _ ?_
    have alt : wt x.val.val = 14 ∨ wt (x.val+a).val = 14 := by omega
    rcases alt with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        hit_missing hd he hdec a (by omega) _ h x.property⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨x.val+a,mem_filter.mpr ⟨mem_univ _,?_⟩,twice _ _⟩
      exact hit_missing hd he hdec a (by omega) _ h ((short a).add_mem x.property (self_short a))
  let f : short a → U := fun z => ⟨z.val,mem z⟩
  have small := Fintype.card_le_of_injective f (by
    intro x y e
    exact Subtype.ext (congrArg (fun u : U => u.val) e))
  rw [Fintype.card_coe,size_rank] at small
  have rank := short_rank a
  have large : 2^5 ≤ 2^Module.finrank (ZMod 2) (short a) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

open scoped Classical in
include hd he hdec hk in
theorem all14_light (hpair : (univ.filter (light (C := C))).card ≤ 7)
    (x : C) (hx : wt x.val = 14) : light x := by
  by_cases has : ∃ a : C, 26 ≤ wt a.val
  · obtain ⟨b,hb⟩ := has
    have ne : wt b.val ≠ 26 := fun h => no26 hd he hdec b hk hpair h
    have t := size_missed b.val
    have ev := he b
    have split : wt b.val = 28 ∨ wt b.val = 30 := by omega
    apply False.elim
    apply no28or30 hd he b split _ hk
    intro y hy
    exact (classify14 hd he hdec b hb _ hy).resolve_right fun h => ne h.2
  obtain ⟨y,hy⟩ := hdec x hx
  have p := he y
  have q := he (y+x)
  have a' : ¬ 26 ≤ wt y.val := fun e => has ⟨_,e⟩
  have b' : ¬ 26 ≤ wt (y+x).val := fun e => has ⟨_,e⟩
  exact ⟨hx,y,by omega,by omega⟩

open scoped Classical in
include hd he hdec hk in
theorem upper14 (hpair : (univ.filter (light (C := C))).card ≤ 7) :
    (univ.filter fun x : C => wt x.val = 14).card ≤ 7 := by
  refine le_trans (card_le_card ?_) hpair
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,all14_light hd he hdec hk hpair _ (mem_filter.mp hx).2⟩

end
end LeanPool.ShortBinaryCodes.General.Base31
