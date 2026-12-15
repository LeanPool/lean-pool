/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRecipientReadback
import Mathlib.Data.List.Nodup

/-! # The recipient-singleton row is a genuine selected physical K4 row -/
@[expose] public section
noncomputable section
namespace C173.Call47

open Call35 Call41

private theorem profile_raw_force_uses (r : Row (Fin 4 × Fin 4)) (hr : r ∈ nativeProfileForceRows) :
    (usedLabels r).Nodup ∧ ∀ x, x ∈ usedLabels r := by
  have hp := coloredRows_preserve_occurrences hr
  exact ⟨hp.nodup_iff.mpr nativeProfile_force_occurrence_nodup,
    fun x ↦ hp.mem_iff.mpr (nativeProfile_force_every_occurrence x)⟩

private theorem profile_pair_distinct {A : Type} (r : Row A) (hn : (usedLabels r).Nodup)
    (k : Color) (x y : A) (h : Atom.pair k x y ∈ r) : x ≠ y := by
  induction r with
  | nil => simp at h
  | cons d r ih =>
    rcases List.mem_cons.mp h with e | hTail
    · subst d
      exact fun he ↦ (List.nodup_cons.mp hn).1 (by rw [he]; exact List.mem_cons_self)
    · cases d
      · exact ih hn.tail hTail
      · exact ih hn.tail.tail hTail

private theorem profile_raw_atom_cases {A : Type} (r : Row A) (x : A)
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

private theorem profile_acceptance_first {A : Type} [DecidableEq A] (s : A → A)
    (r : Row A) (h : r.all (nativeProfilePartnerAtom s) = true)
    (k : Color) (x y : A) (he : Atom.pair k x y ∈ r) : k = .adjacency ∧ s x = y :=
  of_decide_eq_true (List.all_eq_true.mp h _ he)

private theorem profile_acceptance_fixed {A : Type} [DecidableEq A] (s : A → A)
    (r : Row A) (h : r.all (nativeProfilePartnerAtom s) = true)
    (x : A) (hm : Atom.mean x ∈ r) : s x = x :=
  of_decide_eq_true (List.all_eq_true.mp h _ hm)

/-- Matching with a recipient ensures exact agreement with the native
row lookup, including when the chosen occurrence is the second end
of the pair in the canonical recursion order. -/
theorem nativeProfile_force_row_partner_agrees (ρ : NativeProfileForceRecipients)
    (r : Row (Fin 4 × Fin 4)) (hr : r ∈ nativeProfileForceRows)
    (h : r.all (nativeProfilePartnerAtom (nativeProfileRecipientPartner ρ)) = true) :
    nativeProfileRecipientPartner ρ = nativeProfileRowPartner r := by
  obtain ⟨hnd,hfull⟩ := profile_raw_force_uses r hr
  funext x
  rcases profile_raw_atom_cases r x (hfull x) with e | ⟨k,y,e | e⟩
  · exact (profile_acceptance_fixed _ _ h _ e).trans
      (nativeProfile_row_partner_atom_readback r hnd _ e).symm
  · exact (profile_acceptance_first _ _ h _ _ _ e).2.trans
      (nativeProfile_row_partner_atom_readback r hnd _ e).1.symm
  · have hp := (profile_acceptance_first _ _ h _ _ _ e).2
    have hp' := (congrArg (nativeProfileRecipientPartner ρ) hp).symm.trans
      (nativeProfile_recipient_partner_involutive ρ y)
    exact hp'.trans (nativeProfile_row_partner_atom_readback r hnd _ e).2.symm

/-- Every recipient-filtered singleton really is in the native complete
K4 class, with exactly the original four centers available as means.
No candidate recipient is an extraneous row. -/
theorem nativeProfile_force_recipient_row_valid (ρ : NativeProfileForceRecipients)
    (r : Row (Fin 4 × Fin 4))
    (hr : r ∈ nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
      nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList) :
    literalK4 (r.map nativeProfileForceCenterAtom) ∧
      (∀ i, Atom.mean i ∈ r.map nativeProfileForceCenterAtom) ∧
      (∀ k x y, Atom.pair k x y ∈ r → k = .adjacency) := by
  have hrs := List.mem_filter.mp hr
  have hR : r ∈ nativeProfileForceRows := hrs.1
  let s := nativeProfileRecipientPartner ρ
  have hOK : r.all (nativeProfilePartnerAtom s) = true := hrs.2
  obtain ⟨hnd,hfull⟩ := profile_raw_force_uses r hR
  have hA (k x y) (h : Atom.pair k x y ∈ r) := profile_acceptance_first s r hOK k x y h
  have hS : Function.Involutive s := nativeProfile_recipient_partner_involutive ρ
  have hCase (x : Fin 4 × Fin 4) :
      (Atom.mean x ∈ r ∧ s x = x) ∨
        ∃ y, y ≠ x ∧ s x = y ∧ (Atom.pair .adjacency x y ∈ r ∨ Atom.pair .adjacency y x ∈ r) := by
    rcases profile_raw_atom_cases r x (hfull x) with e | ⟨k,y,e | e⟩
    · exact Or.inl ⟨e,profile_acceptance_fixed s r hOK x e⟩
    · obtain ⟨rfl,he⟩ := hA k x y e
      exact Or.inr ⟨y,(profile_pair_distinct r hnd _ _ _ e).symm,he,Or.inl e⟩
    · obtain ⟨rfl,he⟩ := hA k y x e
      exact Or.inr ⟨y,profile_pair_distinct r hnd _ _ _ e,
        (congrArg s he).symm.trans (hS y),Or.inr e⟩
  refine ⟨⟨?_,?_,?_⟩,?_,fun k x y h ↦ (hA k x y h).1⟩
  · intro i j h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    cases a with
    | mean _ => cases he
    | pair k x y =>
      have hc := (Atom.pair.inj he).1
      exact Color.noConfusion (hc.symm.trans (hA k x y ha).1)
  · intro i h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    cases a with
    | mean _ => cases he
    | pair k x y =>
      obtain ⟨_,hi,hj⟩ := Atom.pair.inj he
      have hP := (hA k x y ha).2
      have hsame : ρ x.1 x.2 = x.1 := (congrArg Prod.fst hP).trans (hj.trans hi.symm)
      have hf := (nativeProfile_recipient_fixed_iff ρ x).mpr hsame
      exact profile_pair_distinct r hnd k x y ha (hf.symm.trans hP)
  · intro i j hij
    let x : Fin 4 × Fin 4 := (i,(ρ i).symm j)
    have hDest : (s x).1 = j := (ρ i).apply_symm_apply j
    rcases hCase x with ⟨_,he⟩ | ⟨y,_,hy,e | e⟩
    · exact (hij.ne ((congrArg Prod.fst he).symm.trans hDest)).elim
    · exact Or.inl (List.mem_map.mpr ⟨_,e,by
        change Atom.pair .adjacency i y.1 = _
        rw [← (congrArg Prod.fst hy),hDest]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,e,by
        change Atom.pair .adjacency y.1 i = _
        rw [← (congrArg Prod.fst hy),hDest]⟩)
  · intro i
    let x : Fin 4 × Fin 4 := (i,(ρ i).symm i)
    have hfix : s x = x := (nativeProfile_recipient_fixed_iff ρ x).mpr ((ρ i).apply_symm_apply i)
    rcases hCase x with ⟨hm,_⟩ | ⟨y,hy,he,_⟩
    · exact List.mem_map.mpr ⟨_,hm,rfl⟩
    · exact (hy (he.symm.trans hfix)).elim

end C173.Call47
