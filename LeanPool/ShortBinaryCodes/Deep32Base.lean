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

public import LeanPool.ShortBinaryCodes.Mass32Defs

/-! A centre at distance at least twelve is equivalent to a one-dimensional extension. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Deep32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open scoped Classical in
/-- Every nonzero codeword has weight at least twelve. -/
abbrev far (C : Space 32) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val

/-- The linear span of a code and one additional word. -/
def insertWord (C : Space 32) (y : W) : Space 32 := C ⊔ Submodule.span (ZMod 2) {y}

theorem dist_ge (C : Space 32) (y : W) (r : ℕ) :
    r ≤ distance C y ↔ ∀ x : C, r ≤ wt (x.val + y) := by
  constructor
  · exact fun h x => h.trans (distance_le C y x)
  · intro h
    obtain ⟨x,hx⟩ := nearest C y
    exact (h x).trans_eq hx

open scoped Classical in
theorem outside {C : Space 32} {y : W} (h : 12 ≤ distance C y) : y ∉ C := by
  intro hy
  have z := (dist_ge _ _ _).mp h ⟨y,hy⟩
  change 12 ≤ wt (y + y) at z
  rw [cancelFun] at z
  simp [wt] at z

open scoped Classical in
theorem insert_rank (C : Space 32) (y : W) (out : y ∉ C) :
    Module.finrank (ZMod 2) (insertWord C y) = Module.finrank (ZMod 2) C + 1 := by
  have ny : y ≠ 0 := by rintro rfl; exact out C.zero_mem
  have dis := (Submodule.disjoint_span_singleton' ny).mpr out
  have e := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span (ZMod 2) {y})
  rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton ny] at e
  exact e

theorem insert_far (C : Space 32) (hd : far C) (y : W) (h : 12 ≤ distance C y) :
    far (insertWord C y) := by
  rintro ⟨v,hv⟩ nv
  obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  change 12 ≤ wt v
  rcases Class32.bit a with rfl|rfl
  · rw [zero_smul,add_zero] at e
    rw [← e]
    apply hd ⟨x,hx⟩
    intro eq
    apply nv
    exact Subtype.ext (e.symm.trans (congrArg (fun u : C => u.val) eq))
  · rw [one_smul] at e
    rw [← e]
    exact (dist_ge _ _ _).mp h ⟨x,hx⟩

open scoped Classical in
theorem far_of_parent {C D : Space 32} (le : C ≤ D) (hd : far D) (y : W) (hy : y ∈ D)
    (out : y ∉ C) : 12 ≤ distance C y := by
  apply (dist_ge _ _ _).mpr
  intro x
  apply hd ⟨_,D.add_mem (le x.property) hy⟩
  intro he
  apply out
  have h : x.val + y = 0 := congrArg (fun u : D => u.val) he
  have e : x.val + (x.val + y) = x.val + 0 := congrArg (x.val + ·) h
  rw [← add_assoc,cancelFun,zero_add,add_zero] at e
  exact e.symm ▸ x.property

open scoped Classical in
theorem far_iff_extension (C : Space 32) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (y : W) : 12 ≤ distance C y ↔
      ∃ D : Space 32, far D ∧ Module.finrank (ZMod 2) D = 11 ∧ C ≤ D ∧ y ∈ D ∧ y ∉ C := by
  refine ⟨fun hy => ⟨insertWord C y,insert_far C hd y hy,?_,le_sup_left,?_,outside hy⟩,?_⟩
  · rw [insert_rank _ _ (outside hy),hk]
  · exact (show Submodule.span (ZMod 2) {y} ≤ insertWord C y from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  · rintro ⟨D,hD,_,hle,hm,hout⟩
    exact far_of_parent hle hD y hm hout

theorem allowed_far (C : Space 32) (hw : Allowed C) : far C := by
  intro x h
  rcases hw x h with a|a|a <;> omega

open scoped Classical in
theorem extended_far (C : Space 32) (hc : ExtendedAllowed C) : far C := by
  intro x h
  by_cases he : x.val = ones
  · rw [he,wt_ones]; decide
  rcases hc.2 x h he with a|a|a <;> omega

open scoped Classical in
/-- The endpoint criterion without a self-complementary hypothesis.
For a space containing the all-one word the equivalence need not hold. -/
theorem far_iff_flip (C : Space 32) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (hn : ones ∉ C) (y : W) : 12 ≤ distance C y ↔ Allowed C ∧ y + ones ∈ C := by
  constructor
  · intro hy
    have hj := insert_far C hd y hy
    have he := Parent32.forced _ hj (by rw [insert_rank _ _ (outside hy),hk])
    have hA : Allowed C := by
      intro x hx
      have hxj : x.val ∈ insertWord C y :=
        (show C ≤ insertWord C y from le_sup_left) x.property
      exact he.2 ⟨x,hxj⟩ (fun h => hx (Subtype.ext (congrArg (fun a : insertWord C y => a.val) h)))
        (fun e => hn ((show x.val = ones from e) ▸ x.property))
    obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp he.1
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases Class32.bit a with rfl|rfl
    · rw [zero_smul,add_zero] at e
      exact (hn (e ▸ hx)).elim
    · rw [one_smul] at e
      refine ⟨hA,?_⟩
      rw [← e,add_left_comm,cancelFun,add_zero]
      exact hx
  · rintro ⟨hw,h⟩
    have mem : y ∈ extension C := by
      have k := (extension C).add_mem (le_extension C h) (ones_mem_extension C)
      rwa [add_assoc,cancelFun,add_zero] at k
    apply far_of_parent (le_extension C) (extended_far _ (extension_allowed C hw)) y mem
    intro e
    have k := C.add_mem e h
    rw [← add_assoc,cancelFun,zero_add] at k
    exact hn k

open scoped Classical in
theorem flip_end (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10)
    (y : W) : 12 ≤ distance C y ↔ y + ones ∈ C := by
  rw [far_iff_flip C (allowed_far C hw) hk (allowed_avoids_ones C hw),and_iff_right hw]

open scoped Classical in
/-- The extremal three-weight condition is detected by a single remote point. -/
theorem characterized (C : Space 32) (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)
    (hn : ones ∉ C) : Allowed C ↔ ∃ y, 12 ≤ distance C y := by
  exact ⟨fun hw => ⟨ones,(flip_end C hw hk _).mpr
    (by rw [cancelFun]; exact C.zero_mem)⟩,
    fun ⟨y,h⟩ => ((far_iff_flip C hd hk hn y).mp h).1⟩

end
end LeanPool.ShortBinaryCodes.General.Deep32
