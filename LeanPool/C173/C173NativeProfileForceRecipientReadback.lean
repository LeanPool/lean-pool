/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRowPartner
import Mathlib.Data.Fintype.EquivFin

/-! # Native K4 rows to physical recipient allocations -/
@[expose] public section
noncomputable section
namespace C173.Call47

open Call35 Call41

/-- Forget the occurrence index only when testing the original graph
shape, not when computing the weight or matching multiplicities. -/
def nativeProfileForceCenterAtom : Atom (Fin 4 × Fin 4) → Atom (Fin 4) :=
  nativeProfileRelabelAtom Prod.fst

/-- The original occurrence-refined Wick list for the actual four-force term. -/
def nativeProfileForceRows : List (Row (Fin 4 × Fin 4)) :=
  coloredRows nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList

theorem nativeProfile_force_every_occurrence (x : Fin 4 × Fin 4) :
    x ∈ nativeProfileForceOccurrenceList := by
  have h : ∀ y : Fin 4 × Fin 4, y ∈ nativeProfileForceOccurrenceList := by decide
  exact h x

private theorem force_row_full_uses (r : Row (Fin 4 × Fin 4)) (hr : r ∈ nativeProfileForceRows) :
    (usedLabels r).Nodup ∧ ∀ x, x ∈ usedLabels r := by
  have hp := coloredRows_preserve_occurrences hr
  exact ⟨hp.nodup_iff.mpr nativeProfile_force_occurrence_nodup,
    fun x ↦ hp.mem_iff.mpr (nativeProfile_force_every_occurrence x)⟩

private theorem force_row_has_mean (r : Row (Fin 4 × Fin 4)) (i : Fin 4)
    (h : Atom.mean i ∈ r.map nativeProfileForceCenterAtom) :
    ∃ k : Fin 4, Atom.mean (i,k) ∈ r := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h
  cases a with
  | mean x =>
    have hi : x.1 = i := Atom.mean.inj he
    rcases x with ⟨j,k⟩
    dsimp only at hi
    subst j
    exact ⟨k,ha⟩
  | pair _ _ _ => cases he

private theorem force_row_has_edge (r : Row (Fin 4 × Fin 4)) (i j : Fin 4)
    (h : Atom.pair .adjacency i j ∈ r.map nativeProfileForceCenterAtom) :
    ∃ k l : Fin 4, Atom.pair .adjacency (i,k) (j,l) ∈ r := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h
  cases a with
  | mean _ => cases he
  | pair c x y =>
    obtain ⟨hC,hi,hj⟩ := Atom.pair.inj he
    rcases x with ⟨i',k⟩
    rcases y with ⟨j',l⟩
    dsimp only at hi hj
    subst c i' j'
    exact ⟨k,l,ha⟩

/-- Every original selected complete row with all its four occupied mean
slots determines a genuine physical recipient permutation at each
center. The readback recovers both ends of every original Wick pair. -/
theorem nativeProfile_force_row_to_recipients (r : Row (Fin 4 × Fin 4))
    (hr : r ∈ nativeProfileForceRows)
    (hK : literalK4 (r.map nativeProfileForceCenterAtom))
    (hM : ∀ i, Atom.mean i ∈ r.map nativeProfileForceCenterAtom) :
    ∃ ρ : NativeProfileForceRecipients,
      nativeProfileRecipientPartner ρ = nativeProfileRowPartner r := by
  obtain ⟨hnd,hFull⟩ := force_row_full_uses r hr
  let f (i k : Fin 4) := (nativeProfileRowPartner r (i,k)).1
  have hSur (i : Fin 4) : Function.Surjective (f i) := by
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · rcases hK.2.2 i j h with e | e
      · obtain ⟨k,l,h⟩ := force_row_has_edge r i j e
        exact ⟨k,congrArg Prod.fst (nativeProfile_row_partner_atom_readback r hnd _ h).1⟩
      · obtain ⟨k,l,h⟩ := force_row_has_edge r j i e
        exact ⟨l,congrArg Prod.fst (nativeProfile_row_partner_atom_readback r hnd _ h).2⟩
    · obtain ⟨k,h⟩ := force_row_has_mean r i (hM i)
      exact ⟨k,congrArg Prod.fst (nativeProfile_row_partner_atom_readback r hnd _ h)⟩
    · rcases hK.2.2 j i h with e | e
      · obtain ⟨k,l,h⟩ := force_row_has_edge r j i e
        exact ⟨l,congrArg Prod.fst (nativeProfile_row_partner_atom_readback r hnd _ h).2⟩
      · obtain ⟨k,l,h⟩ := force_row_has_edge r i j e
        exact ⟨k,congrArg Prod.fst (nativeProfile_row_partner_atom_readback r hnd _ h).1⟩
  let ρ (i : Fin 4) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (f i) ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hSur i,rfl⟩)
  refine ⟨ρ,?_⟩
  funext x
  let z := nativeProfileRowPartner r x
  have hInv : nativeProfileRowPartner r z = x :=
    nativeProfile_row_partner_involution_on_labels r hnd x (hFull x)
  change (z.1,(ρ z.1).symm x.1) = z
  refine Prod.ext ?_ ?_
  · rfl
  apply (ρ z.1).injective
  rw [(ρ z.1).apply_symm_apply]
  change x.1 = (nativeProfileRowPartner r (z.1,z.2)).1
  exact (congrArg Prod.fst hInv).symm

/-- Distinct physical recipient arrays have distinct involutions on
the actual leg occurrences. -/
theorem nativeProfile_recipient_partner_injective :
    Function.Injective nativeProfileRecipientPartner := by
  intro ρ σ h
  funext i
  apply Equiv.ext
  intro j
  exact congrArg Prod.fst (congrFun h (i,j))

/-- There is an exact singleton for each native physical recipient array. -/
theorem nativeProfile_force_recipient_exact_row (ρ : NativeProfileForceRecipients) :
    ∃ r, nativeProfilePartnerRows (nativeProfileRecipientPartner ρ)
      nativeProfileForceOccurrenceList.length nativeProfileForceOccurrenceList = [r] :=
  nativeProfile_partner_rows_exactly_one _ (nativeProfile_recipient_partner_involutive ρ)
    _ _ nativeProfile_force_occurrence_nodup le_rfl (fun x _ ↦
      nativeProfile_force_every_occurrence (nativeProfileRecipientPartner ρ x))

end C173.Call47
