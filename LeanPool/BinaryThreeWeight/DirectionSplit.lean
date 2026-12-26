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

public import LeanPool.BinaryThreeWeight.DirectionCount

/-! The two nonprincipal character values force the high-correlation
directions to be the union of two punctured complementary subgroups. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
open Finset Bias
variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → ℤ}

open scoped Classical in
/-- Two elements coincide or the autocorrelation at their sum is 32. -/
def Near (f : G → ℤ) (x y : G) := x = y ∨ x+y ∈ dirs f
open scoped Classical in
/-- The directions of autocorrelation 32 near `x`. -/
noncomputable def part (f : G → ℤ) (x : G) := (dirs f).filter (Near f x)

theorem Near.symm {x y : G} (r : Near f x y) : Near f y x := by
  simpa only [Near,eq_comm (a:=y),add_comm y x] using r

open scoped Classical in
theorem mem_part {x y : G} : y ∈ part f x ↔ y ∈ dirs f ∧ Near f x y := mem_filter

variable (h : SmallCubic f)
include h

open scoped Classical in
theorem zero_out : (0:G) ∉ dirs f := by simp [dirs,h.base]

open scoped Classical in
theorem near_trans (sep : Separates G) {x y z : G}
    (hx : x ∈ dirs f) (hy : y ∈ dirs f) (hz : z ∈ dirs f)
    (xy : Near f x y) (yz : Near f y z) : Near f x z := by
  rcases xy with e|a
  · rw [e]; exact yz
  rcases yz with e|b
  · rw [← e]; exact .inr a
  by_contra bad
  have xz : x ≠ z := fun e => bad (.inl e)
  have notin : x+z ∉ dirs f := fun e => bad (.inr e)
  have nz : x+z ≠ 0 := fun e => xz (add_right_cancel (e.trans (h.dbl z).symm))
  let M := (dirs f).filter fun v => v+(x+z) ∈ dirs f
  have step (u v : G) : u + (u+v) = v := by rw [← add_assoc,h.dbl,zero_add]
  have step' (u v : G) : v + (u+v) = u := by rw [add_comm u v,step]
  have exactM : ({x,z} : Finset G) = M := by
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact mem_filter.mpr ⟨hx,by rw [step]; exact hz⟩
      · exact mem_filter.mpr ⟨hz,by rw [step']; exact hx⟩
    rw [show M.card = _ from h.intersections sep _ nz,ite_eq_right notin]
    simp [xz]
  have new : x+y ∈ M := by
    refine mem_filter.mpr ⟨a,?_⟩
    rw [add_add_add_comm,h.dbl,zero_add]
    exact b
  rw [← exactM,mem_insert,mem_singleton] at new
  rcases new with e|e
  · exact h.zero_out ((add_left_cancel (e.trans (add_zero x).symm) : y = 0) ▸ hy)
  exact notin (by rw [← e,step]; exact hy)

open scoped Classical in
theorem part_card (sep : Separates G) {x : G} (hx : x ∈ dirs f) : (part f x).card = 7 := by
  have nz : x ≠ 0 := fun e => h.zero_out (e ▸ hx)
  let M := (dirs f).filter fun v => v+x ∈ dirs f
  have eq : part f x = insert x M := by
    ext y
    simp only [part,M,mem_insert,mem_filter,Near,add_comm x y]
    by_cases e : y = x
    · simp [e,hx]
    simp [e,Ne.symm e]
  have out : x ∉ M := by simp [M,h.dbl,h.zero_out]
  rw [eq,card_insert_of_notMem out,show M.card = _ from h.intersections sep x nz,ite_eq_left hx]

open scoped Classical in
theorem is_group (sep : Separates G) {x : G} (hx : x ∈ dirs f) :
    ∃ U : AddSubgroup G, Fintype.card U = 8 ∧ ∀ v, v ∈ U ↔ v = 0 ∨ v ∈ part f x := by
  let U : AddSubgroup G := {
    carrier := (insert 0 (part f x) : Finset G)
    zero_mem' := mem_insert_self _ _
    add_mem' := by
      intro v w hv hw
      change v ∈ insert 0 (part f x) at hv
      change w ∈ insert 0 (part f x) at hw
      change v+w ∈ insert 0 (part f x)
      rcases mem_insert.mp hv with rfl|t
      · rwa [zero_add]
      rcases mem_insert.mp hw with rfl|r
      · rw [add_zero]; exact hv
      obtain ⟨v0,xv⟩ := mem_part.mp t
      obtain ⟨w0,xw⟩ := mem_part.mp r
      rcases h.near_trans sep v0 hx w0 xv.symm xw with e|vw
      · rw [e,h.dbl]; exact mem_insert_self _ _
      have close : Near f v (v+w) := .inr (by rw [← add_assoc,h.dbl,zero_add]; exact w0)
      exact mem_insert_of_mem (mem_part.mpr ⟨vw,h.near_trans sep hx v0 vw xv close⟩)
    neg_mem' := by
      intro v hv
      rwa [neg_eq_of_add_eq_zero_right (h.dbl v)] }
  refine ⟨U,?_,fun v => mem_insert⟩
  have out : 0 ∉ part f x := fun e => h.zero_out (mem_part.mp e).1
  rw [Fintype.card_subtype]
  have eq : (univ.filter fun y => y ∈ U) = insert 0 (part f x) := by
    ext v
    rw [mem_filter, and_iff_right (mem_univ _)]
    rfl
  rw [eq,card_insert_of_notMem out,h.part_card sep hx]

omit h in
open scoped Classical in
/-- Two subgroups of order eight meet only at zero and give the directions of correlation 32. -/
def Split (f : G → ℤ) :=
  ∃ U W : AddSubgroup G, Fintype.card U = 8 ∧ Fintype.card W = 8 ∧
    (∀ v, v ∈ U → v ∈ W → v = 0) ∧
    ∀ v, ac f v = 32 ↔ v ≠ 0 ∧ (v ∈ U ∨ v ∈ W)

open scoped Classical in
theorem split_dirs (sep : Separates G) : Split f := by
  have n : (dirs f).card = 14 := h.count_high
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (dirs f).card by omega)
  have nc : ¬ dirs f ⊆ part f x := by
    intro k
    have t := card_le_card k
    rw [n,h.part_card sep hx] at t
    omega
  obtain ⟨y,hy,notin⟩ := not_subset.mp nc
  have dis : Disjoint (part f x) (part f y) := by
    rw [disjoint_left]
    intro v hv hw
    obtain ⟨hv',xv⟩ := mem_part.mp hv
    have yv := (mem_part.mp hw).2
    exact notin (mem_part.mpr ⟨hy,h.near_trans sep hx hv' hy xv yv.symm⟩)
  have cover : part f x ∪ part f y = dirs f := by
    apply eq_of_subset_of_card_le
    · intro v e
      exact (mem_union.mp e).elim (fun k => (mem_part.mp k).1) (fun k => (mem_part.mp k).1)
    rw [card_union_of_disjoint dis,h.part_card sep hx,h.part_card sep hy,n]
  obtain ⟨U,hu,eu⟩ := h.is_group sep hx
  obtain ⟨W,hw,ew⟩ := h.is_group sep hy
  refine ⟨U,W,hu,hw,?_,?_⟩
  · intro v m t
    by_contra nz
    exact disjoint_left.mp dis ((eu _).mp m |>.resolve_left nz) ((ew _).mp t |>.resolve_left nz)
  intro v
  have r : ac f v = 32 ↔ v ∈ part f x ∪ part f y := by
    rw [cover]
    simp [dirs]
  by_cases e : v = 0
  · simp [e,h.base]
  rw [r,mem_union,eu,ew]
  simp [e]

end LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
