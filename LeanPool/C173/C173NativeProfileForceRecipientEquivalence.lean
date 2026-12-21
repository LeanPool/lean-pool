/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRecipientValidity
import Mathlib.Data.List.Nodup

/-! # Exact one-to-one original selected force rows and physical recipients -/
@[expose] public section
noncomputable section
namespace C173.Call47

open Call35 Call41

/-- The surviving occurrence-resolved rows of the physical all-force tuple.
The adjacency-only condition is later discharged by native K4 capacity. -/
def NativeProfileForceSelectedRow : Type :=
  {r : Row (Fin 4 × Fin 4) // r ∈ nativeProfileForceRows ∧
     literalK4 (r.map nativeProfileForceCenterAtom) ∧
     (∀ i, Atom.mean i ∈ r.map nativeProfileForceCenterAtom) ∧
     (∀ k x y, Atom.pair k x y ∈ r → k = .adjacency)}

/-- The unique original surviving row for the given recipient array. -/
def nativeProfileForceRecipientRow (ρ : NativeProfileForceRecipients) : Row (Fin 4 × Fin 4) :=
  Classical.choose (nativeProfile_force_recipient_exact_row ρ)

private theorem forceRecipientRow_spec (ρ : NativeProfileForceRecipients) :
    nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
      nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList =
        [nativeProfileForceRecipientRow ρ] :=
  Classical.choose_spec (nativeProfile_force_recipient_exact_row ρ)

theorem nativeProfile_forceRecipientRow_mem (ρ : NativeProfileForceRecipients) :
    nativeProfileForceRecipientRow ρ ∈ nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
      nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList := by
  rw [forceRecipientRow_spec]
  exact List.mem_cons_self

/-- The recipient row together with its original selection and validity proofs. -/
def nativeProfileForceRecipientSelectedRow (ρ : NativeProfileForceRecipients) :
    NativeProfileForceSelectedRow :=
  ⟨nativeProfileForceRecipientRow ρ,(List.mem_filter.mp (nativeProfile_forceRecipientRow_mem ρ)).1,
    nativeProfile_force_recipient_row_valid ρ _ (nativeProfile_forceRecipientRow_mem ρ)⟩

/-- Literal row equivalence: exactly one row of the original Wick
recursion per physical recipient array, modulo no identifications of
distinct original leg occurrences. -/
def nativeProfileForceRecipientEquiv :
    NativeProfileForceRecipients ≃ NativeProfileForceSelectedRow :=
  Equiv.ofBijective nativeProfileForceRecipientSelectedRow (by
    constructor
    · intro ρ σ h
      have hEq : nativeProfileForceRecipientRow ρ = nativeProfileForceRecipientRow σ :=
        congrArg Subtype.val h
      have hP (τ : NativeProfileForceRecipients) : nativeProfileRecipientPartner τ =
          nativeProfileRowPartner (nativeProfileForceRecipientRow τ) :=
        nativeProfile_force_row_partner_agrees τ _
          (List.mem_filter.mp (nativeProfile_forceRecipientRow_mem τ)).1
          (List.mem_filter.mp (nativeProfile_forceRecipientRow_mem τ)).2
      apply nativeProfile_recipient_partner_injective
      rw [hP ρ,hP σ,hEq]
    · rintro ⟨r,hr,hK,hM,hA⟩
      obtain ⟨ρ,hρ⟩ := nativeProfile_force_row_to_recipients r hr hK hM
      have hp := coloredRows_preserve_occurrences hr
      have hnd := hp.nodup_iff.mpr nativeProfile_force_occurrence_nodup
      have hAccept := nativeProfile_row_partner_accepts r hnd hA
      have hMem : r ∈ nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
          nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList :=
        List.mem_filter.mpr ⟨hr,by rw [hρ]; exact hAccept⟩
      rw [forceRecipientRow_spec] at hMem
      exact ⟨ρ,Subtype.ext ((List.mem_singleton.mp hMem).symm)⟩)

/-- The equivalence preserves the original row partner, not just cardinality. -/
theorem nativeProfile_force_recipient_equiv_partner (ρ : NativeProfileForceRecipients) :
    nativeProfileRowPartner (nativeProfileForceRecipientEquiv ρ).val =
      nativeProfileRecipientPartner ρ :=
  (nativeProfile_force_row_partner_agrees ρ _
    (List.mem_filter.mp (nativeProfile_forceRecipientRow_mem ρ)).1
    (List.mem_filter.mp (nativeProfile_forceRecipientRow_mem ρ)).2).symm

/-- Every selected row occurs once in the original full occurrence-resolved
Wick list. This prevents a subsequent Finset reindex from changing weights. -/
theorem nativeProfile_force_selected_count (r : NativeProfileForceSelectedRow) :
    nativeProfileForceRows.count r.val = 1 := by
  let ρ := nativeProfileForceRecipientEquiv.symm r
  have hR : nativeProfileForceRecipientRow ρ = r.val :=
    congrArg Subtype.val (nativeProfileForceRecipientEquiv.apply_symm_apply r)
  have hEq := forceRecipientRow_spec ρ
  unfold nativeProfilePartnerRows at hEq
  rw [hR] at hEq
  have hc : r.val ∈ nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
      nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList := by
    rw [← hR]
    exact nativeProfile_forceRecipientRow_mem ρ
  have hCount := List.count_filter (l := nativeProfileForceRows) (a := r.val)
    (p := fun w ↦ w.all (nativeProfilePartnerAtom (nativeProfileRecipientPartner ρ)))
    (List.mem_filter.mp hc).2
  unfold nativeProfileForceRows at hCount ⊢
  rw [hEq] at hCount
  simpa using hCount.symm

end C173.Call47
