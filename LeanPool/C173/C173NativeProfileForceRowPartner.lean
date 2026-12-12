/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePartnerRows
import Mathlib.Data.List.Basic

/-! # Readback of each actual matching into its occasion partner map -/
@[expose] public section
namespace C173.Call47

open Call35

/-- Read the original occurrence's partner from its generated row.
The default is irrelevant whenever that literal occurrence is in the row. -/
def nativeProfileRowPartner {A : Type} [DecidableEq A] : Row A → A → A
  | [], x => x
  | .mean a :: r, x => if x = a then x else nativeProfileRowPartner r x
  | .pair _ a b :: r, x => if x = a then b else if x = b then a else nativeProfileRowPartner r x

private theorem profile_row_atom_used {A : Type} (r : Row A) (a : Atom A) (ha : a ∈ r) :
    match a with
    | .mean x => x ∈ usedLabels r
    | .pair _ x y => x ∈ usedLabels r ∧ y ∈ usedLabels r := by
  induction r with
  | nil => simp at ha
  | cons d r ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst d
      cases a <;> simp [usedLabels]
    · have hAll := ih h
      cases a <;> cases d <;> simp_all [usedLabels]

/-- Both ends of every original paired occurrence, and every singleton
occurrence, are recovered by lookup in its row. Other atoms cannot
shadow a distinct original occurrence. -/
theorem nativeProfile_row_partner_atom_readback {A : Type} [DecidableEq A]
    (r : Row A) (hnd : (usedLabels r).Nodup) (a : Atom A) (ha : a ∈ r) :
    match a with
    | .mean x => nativeProfileRowPartner r x = x
    | .pair _ x y => nativeProfileRowPartner r x = y ∧ nativeProfileRowPartner r y = x := by
  induction r with
  | nil => simp at ha
  | cons d r ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst d
      cases a with
      | mean x => simp [nativeProfileRowPartner]
      | pair k x y =>
        have hxy : y ≠ x := fun e ↦ (List.nodup_cons.mp hnd).1
          (by simpa only [← e] using (List.mem_cons_self : y ∈ y :: usedLabels r))
        simp [nativeProfileRowPartner,hxy]
    · have hUsed := profile_row_atom_used r a h
      have hd (x : A) (hx : x ∈ usedLabels r) :
          nativeProfileRowPartner (d::r) x = nativeProfileRowPartner r x := by
        cases d with
        | mean j =>
          have hne : x ≠ j := fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hx)
          simp [nativeProfileRowPartner,hne]
        | pair k j l =>
          have h1 : x ≠ j := fun e ↦ (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem l (e ▸ hx))
          have h2 : x ≠ l := fun e ↦ (List.nodup_cons.mp hnd.tail).1 (e ▸ hx)
          simp [nativeProfileRowPartner,h1,h2]
      have hR : (usedLabels r).Nodup := by
        cases d
        · exact hnd.tail
        · exact hnd.tail.tail
      have hTail := ih hR h
      cases a with
      | mean x => exact (hd x hUsed).trans hTail
      | pair k x y => exact ⟨(hd x hUsed.1).trans hTail.1,(hd y hUsed.2).trans hTail.2⟩

private theorem profile_used_label_cases {A : Type} (r : Row A) (x : A)
    (h : x ∈ usedLabels r) :
    Atom.mean x ∈ r ∨ ∃ k y, Atom.pair k x y ∈ r ∨ Atom.pair k y x ∈ r := by
  induction r with
  | nil => simp [usedLabels] at h
  | cons d r ih =>
    cases d with
    | mean a =>
      rcases List.mem_cons.mp h with e | h
      · exact Or.inl (e ▸ List.mem_cons_self ..)
      · rcases ih h with hm | ⟨k,y,he | he⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr ⟨k,y,Or.inl (List.mem_cons_of_mem _ he)⟩
        · exact Or.inr ⟨k,y,Or.inr (List.mem_cons_of_mem _ he)⟩
    | pair k a b =>
      rcases List.mem_cons.mp h with e | h
      · exact Or.inr ⟨k,b,Or.inl (e ▸ List.mem_cons_self ..)⟩
      rcases List.mem_cons.mp h with e | h
      · exact Or.inr ⟨k,a,Or.inr (e ▸ List.mem_cons_self ..)⟩
      rcases ih h with hm | ⟨k,y,he | he⟩
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr ⟨k,y,Or.inl (List.mem_cons_of_mem _ he)⟩
      · exact Or.inr ⟨k,y,Or.inr (List.mem_cons_of_mem _ he)⟩

/-- The measured surviving row's literal partner lookup is involutive
on each actual occupied occurrence, with no external pairing chosen. -/
theorem nativeProfile_row_partner_involution_on_labels {A : Type} [DecidableEq A]
    (r : Row A) (hnd : (usedLabels r).Nodup) (x : A) (hx : x ∈ usedLabels r) :
    nativeProfileRowPartner r (nativeProfileRowPartner r x) = x := by
  rcases profile_used_label_cases r x hx with hm | ⟨k,y,he | he⟩
  · have h := nativeProfile_row_partner_atom_readback r hnd _ hm
    exact (congrArg (nativeProfileRowPartner r) h).trans h
  · have h := nativeProfile_row_partner_atom_readback r hnd _ he
    exact (congrArg (nativeProfileRowPartner r) h.1).trans h.2
  · have h := nativeProfile_row_partner_atom_readback r hnd _ he
    exact (congrArg (nativeProfileRowPartner r) h.2).trans h.1

/-- Any all-adjacency generated row with distinct actual IDs is accepted
by its own original partner map. -/
theorem nativeProfile_row_partner_accepts {A : Type} [DecidableEq A]
    (r : Row A) (hnd : (usedLabels r).Nodup)
    (hAdj : ∀ k x y, Atom.pair k x y ∈ r → k = .adjacency) :
    r.all (nativeProfilePartnerAtom (nativeProfileRowPartner r)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have h := nativeProfile_row_partner_atom_readback r hnd a ha
  cases a with
  | mean x => exact decide_eq_true h
  | pair k x y => exact decide_eq_true ⟨hAdj k x y ha,h.1⟩

end C173.Call47
