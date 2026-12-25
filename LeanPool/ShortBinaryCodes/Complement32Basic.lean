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

public import LeanPool.ShortBinaryCodes.Complement32Defs

/-! Weight and dimension under extension by the all-ones word. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open Finset
noncomputable section

open scoped Classical in
theorem ones_ne_zero : ones ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun h 0)

theorem wt_ones : wt ones = 32 := by
  simp [wt, ones]

open scoped Classical in
theorem wt_flip (x : Fin 32 → ZMod 2) : wt x + wt (x + ones) = 32 := by
  have bit : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
  simp only [wt, Pi.add_apply, ones, bit, card_filter_add_card_filter_not,
    card_univ, Fintype.card_fin]

open scoped Classical in
theorem allowed_avoids_ones (C : Space 32) (hw : Allowed C) : ones ∉ C := by
  intro h
  have w := hw ⟨_, h⟩ (fun he => ones_ne_zero (congrArg Subtype.val he))
  change wt ones = 12 ∨ wt ones = 16 ∨ wt ones = 20 at w
  simp [wt_ones] at w

open scoped Classical in
theorem disjoint_line_iff (E : Space 32) : Disjoint E line ↔ ones ∉ E :=
  Submodule.disjoint_span_singleton' ones_ne_zero

open scoped Classical in
theorem ones_mem_line : ones ∈ line :=
  Submodule.mem_span_singleton_self ones

open scoped Classical in
theorem ones_mem_extension (C : Space 32) : ones ∈ extension C :=
  (show line ≤ extension C from le_sup_right) ones_mem_line

theorem le_extension (C : Space 32) : C ≤ extension C := le_sup_left

open scoped Classical in
theorem extension_eq_self (D : Space 32) (hd : ones ∈ D) : extension D = D := by
  have h : line ≤ D := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd)
  exact sup_eq_left.mpr h

open scoped Classical in
theorem mem_extension_iff (C : Space 32) (y : Fin 32 → ZMod 2) :
    y ∈ extension C ↔ ∃ (x : C) (a : ZMod 2), x.val + a • ones = y := by
  constructor
  · intro hy
    obtain ⟨x,hx,z,hz,e⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨⟨x,hx⟩, a, e⟩
  · rintro ⟨x,a,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,x.property,_,line.smul_mem a ones_mem_line,rfl⟩

open scoped Classical in
theorem extension_finrank (C : Space 32) (h : ones ∉ C) :
    Module.finrank (ZMod 2) (extension C) = Module.finrank (ZMod 2) C + 1 := by
  have hline : Module.finrank (ZMod 2) line = 1 := finrank_span_singleton ones_ne_zero
  have dis := (disjoint_line_iff C).mpr h
  have e := Submodule.finrank_sup_add_finrank_inf_eq C line
  rw [dis.eq_bot, finrank_bot, add_zero, hline] at e
  exact e

open scoped Classical in
theorem extension_allowed (C : Space 32) (hw : Allowed C) :
    ExtendedAllowed (extension C) := by
  refine ⟨ones_mem_extension C, ?_⟩
  rintro ⟨y,hy⟩ h0 h1
  obtain ⟨x,a,rfl⟩ := (mem_extension_iff C y).mp hy
  have bits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  change wt (x.val + a • ones) = 12 ∨ wt (x.val + a • ones) = 16 ∨
    wt (x.val + a • ones) = 20
  rcases bits a with rfl|rfl
  · rw [zero_smul, add_zero]
    exact hw x (by intro e; apply h0; apply Subtype.ext; simp [e])
  · rw [one_smul]
    have hx : x ≠ 0 := by
      intro e
      apply h1
      change x.val + (1 : ZMod 2) • ones = ones
      simp [e]
    have t := wt_flip x.val
    rcases hw x hx with a|a|a <;> omega

theorem extension_spec (C : Space 32) (hw : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    ExtendedAllowed (extension C) ∧ Module.finrank (ZMod 2) (extension C) = 11 := by
  exact ⟨extension_allowed C hw, by rw [extension_finrank C (allowed_avoids_ones C hw), hk]⟩

theorem IsComplement.le {D E : Space 32} (he : IsComplement D E) : E ≤ D :=
  he.2 ▸ le_extension E

open scoped Classical in
theorem IsComplement.avoids {D E : Space 32} (he : IsComplement D E) : ones ∉ E :=
  (disjoint_line_iff E).mp he.1

theorem complement_spec (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (E : Space 32) (he : IsComplement D E) :
    Allowed E ∧ Module.finrank (ZMod 2) E = 10 := by
  constructor
  · intro x hx
    exact hd.2 ⟨x.val, he.le x.property⟩
      (fun h => hx (Subtype.ext (congrArg (fun y : D => y.val) h)))
      (fun h => he.avoids (h ▸ x.property))
  · rw [← he.2, extension_finrank E he.avoids] at hk
    omega

end
end LeanPool.ShortBinaryCodes.General.Sharp32
