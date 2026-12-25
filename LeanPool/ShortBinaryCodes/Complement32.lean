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

public import LeanPool.ShortBinaryCodes.Complement32Count
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! The self-complementary extensions, their weight distribution and the
weight distributions of their ten-dimensional admissible subspaces. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open Finset
noncomputable section

open scoped Classical in
/-- Split the extension into the original code and its translate by ones. -/
theorem extension_split (C : Space 32) (hc : ones ∉ C) :
    ∃ e : (C ⊕ C) ≃ extension C,
      (∀ x : C, (e (.inl x)).val = x.val) ∧
      (∀ x : C, (e (.inr x)).val = x.val + ones) := by
  have outside (x : C) : x.val + ones ∉ C := by
    intro hx
    exact hc ((C.add_mem_iff_right x.property).mp hx)
  let q : C ⊕ C → extension C :=
    Sum.elim (fun x => ⟨x.val, le_extension C x.property⟩)
      (fun x => ⟨x.val + ones, (extension C).add_mem
        (le_extension C x.property) (ones_mem_extension C)⟩)
  have bij : Function.Bijective q := by
    constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : extension C => z.val) h))
      · have e : x.val = y.val + ones := congrArg (fun z : extension C => z.val) h
        exact (outside y (e ▸ x.property)).elim
      · have e : x.val + ones = y.val := congrArg (fun z : extension C => z.val) h
        exact (outside x (e.symm ▸ y.property)).elim
      · have e : x.val + ones = y.val + ones := congrArg (fun z : extension C => z.val) h
        exact congrArg Sum.inr (Subtype.ext (add_right_cancel e))
    · rintro ⟨y,hy⟩
      obtain ⟨x,a,rfl⟩ := (mem_extension_iff C y).mp hy
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
      · refine ⟨.inl x,Subtype.ext ?_⟩
        change x.val = x.val + (0 : ZMod 2) • ones
        rw [zero_smul,add_zero]
      · refine ⟨.inr x,Subtype.ext ?_⟩
        change x.val + ones = x.val + (1 : ZMod 2) • ones
        rw [one_smul]
  exact ⟨Equiv.ofBijective q bij, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
theorem countAt_extension (C : Space 32) (hc : ones ∉ C) (t : ℕ) (ht : t ≤ 32) :
    countAt (extension C) t = countAt C t + countAt C (32-t) := by
  let : Fintype C := Fintype.ofFinite C
  let : Fintype (extension C) := Fintype.ofFinite _
  obtain ⟨e,h0,h1⟩ := extension_split C hc
  have add := Equiv.sum_comp e (fun x => if wt x.val = t then (1 : ℕ) else 0)
  have flip (x : C) : wt (x.val + ones) = t ↔ wt x.val = 32-t := by
    have h := wt_flip x.val
    omega
  rw [Fintype.sum_sum_type] at add
  simp only [h0, h1, flip, ← card_filter] at add
  exact add.symm

open scoped Classical in
private theorem endpoints (C : Space 32) (hw : Allowed C) :
    countAt C 0 = 1 ∧ countAt C 32 = 0 := by
  let : Fintype C := Fintype.ofFinite C
  have zero (x : C) : wt x.val = 0 ↔ x = 0 := by
    by_cases h : x = 0
    · subst x; simp [wt]
    rcases hw x h with a|a|a <;> simp [a,h]
  have top (x : C) : wt x.val ≠ 32 := by
    by_cases h : x = 0
    · subst x; simp [wt]
    rcases hw x h with a|a|a <;> omega
  constructor
  · unfold countAt
    exact Finset.card_eq_one.mpr ⟨0, by ext x; simp [zero]⟩
  · simp [countAt, top]

theorem extension_spectrum (C : Space 32) (hw : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) : ExtendedSpectrum (extension C) := by
  have count := countAt_extension C (allowed_avoids_ones C hw)
  obtain ⟨h0,h32⟩ := endpoints C hw
  unfold ExtendedSpectrum
  rw [count 0 (by decide), count 12 (by decide), count 16 (by decide),
      count 20 (by decide), count 32 (by decide)]
  rcases spectrum C hw hk with ⟨_,a,b,c⟩|⟨_,a,b,c⟩ <;>
    norm_num [h0, h32, a, b, c]

theorem extended_spectrum (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : ExtendedSpectrum D := by
  have he := coordinate_complement D hd.1 0
  obtain ⟨ha,hn⟩ := complement_spec D hd hk _ he
  rw [← he.2]
  exact extension_spectrum _ ha hn

/-- The complementary subspaces are exactly the ten-dimensional subcodes
satisfying the original three-weight restriction. -/
theorem complement_iff (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (E : Space 32) :
    IsComplement D E ↔ E ≤ D ∧ Allowed E ∧ Module.finrank (ZMod 2) E = 10 := by
  constructor
  · intro he
    exact ⟨he.le, complement_spec D hd hk E he⟩
  · rintro ⟨hle,hw,hn⟩
    refine ⟨(disjoint_line_iff E).mpr (allowed_avoids_ones E hw), ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd.1))
    · exact (extension_spec E hw hn).2.trans hk.symm

/-- Counts with the entire weight distribution specified. -/
theorem complement_distributions (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card {E : Space 32 // IsComplement D E ∧ Realizes E 1 310 527 186} = 32 ∧
    Nat.card {E : Space 32 // IsComplement D E ∧ Realizes E 0 246 527 250} = 992 := by
  obtain ⟨spec,_,ho,hz⟩ := selfComplementary D hd hk
  constructor
  · refine (Nat.card_congr (Equiv.subtypeEquivRight ?_)).trans ho
    intro E
    apply and_congr_right
    intro he
    obtain ⟨ha,hn⟩ := spec E he
    exact ⟨fun h => h.1, fun h => (spectrum E ha hn).resolve_left
      (fun a => Nat.zero_ne_one (a.1.symm.trans h))⟩
  · refine (Nat.card_congr (Equiv.subtypeEquivRight ?_)).trans hz
    intro E
    apply and_congr_right
    intro he
    obtain ⟨ha,hn⟩ := spec E he
    exact ⟨fun h => h.1, fun h => (spectrum E ha hn).resolve_right
      (fun a => Nat.zero_ne_one (h.symm.trans a.1))⟩

/-- The largest dimension of an extension containing the all-ones word
and having the stated weight restriction is eleven. -/
theorem extended_optimal :
    (∀ D : Space 32, ExtendedAllowed D → Module.finrank (ZMod 2) D ≤ 11) ∧
    ∃ D : Space 32, ExtendedAllowed D ∧ Module.finrank (ZMod 2) D = 11 ∧
      ExtendedSpectrum D ∧ ComplementCounts D := by
  constructor
  · intro D hd
    let E := graph D (coordinate D 0)
    have he : IsComplement D E := coordinate_complement D hd.1 0
    have hw : Allowed E := by
      intro x hx
      exact hd.2 ⟨x.val,he.le x.property⟩
        (fun h => hx (Subtype.ext (congrArg (fun y : D => y.val) h)))
        (fun h => he.avoids (h ▸ x.property))
    have upper := length32 E hw
    rw [← he.2, extension_finrank E he.avoids]
    omega
  · obtain ⟨C,hw,hk,_,_⟩ := optimal.2
    obtain ⟨hd,hn⟩ := extension_spec C hw hk
    exact ⟨_,hd,hn,extension_spectrum C hw hk,complements C hw hk⟩

end
end LeanPool.ShortBinaryCodes.General.Sharp32
