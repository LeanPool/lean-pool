/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourVisibleReindex
public import LeanPool.C173.C173NativeProfileFourTimeKernelNative
import Mathlib.Tactic.Ring

/-! # Physical mean/edge factors of each original recipient row -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

open Call35 Call40 Call41 SpringProfile

/-- Actual force leg supplying the given local recipient, with the
physical ordinary/transformed tag retained. -/
def nativeProfileRecipientTag (ρ : NativeProfileForceRecipients) (i j : Fin 4) : Fin 4 × Bool :=
  nativeProfileForceOccurrenceTag (i, (ρ i).symm j)

private theorem recipient_row_factor_induction
    (μ : Fin 4 × Bool → ℝ) (C : Color → (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ)
    (M : Fin 4 → ℝ) (E : Fin 4 × Fin 4 → ℝ)
    (r : Row (Fin 4 × Fin 4))
    (hm : ∀ x, Atom.mean x ∈ r → μ (nativeProfileForceOccurrenceTag x) = M x.1)
    (hp : ∀ k x y, Atom.pair k x y ∈ r → k = .adjacency ∧
      C k (nativeProfileForceOccurrenceTag x) (nativeProfileForceOccurrenceTag y) =
        E (if x.1 < y.1 then (x.1, y.1) else (y.1, x.1))) :
    rowValue μ C (nativeProfileForceTaggedRow r) =
      ((nativeProfileRowMeans r).map (fun x ↦ M x.1)).prod *
      ((literalAdjEdges (r.map nativeProfileForceCenterAtom)).map E).prod := by
  induction r with
  | nil => simp [nativeProfileForceTaggedRow, rowValue, nativeProfileRowMeans, literalAdjEdges]
  | cons a r ih =>
    have hMt (x) (h : Atom.mean x ∈ r) := hm x (List.mem_cons_of_mem a h)
    have hPt (k x y) (h : Atom.pair k x y ∈ r) := hp k x y (List.mem_cons_of_mem a h)
    have hh := ih hMt hPt
    cases a with
    | mean x =>
      have hx := hm x List.mem_cons_self
      change μ (nativeProfileForceOccurrenceTag x) * rowValue μ C (nativeProfileForceTaggedRow r) =
        (M x.1 * ((nativeProfileRowMeans r).map (fun x ↦ M x.1)).prod) *
          ((literalAdjEdges (r.map nativeProfileForceCenterAtom)).map E).prod
      rw [hx, hh, mul_assoc]
    | pair k x y =>
      obtain ⟨rfl, hxy⟩ := hp k x y List.mem_cons_self
      by_cases ht : x.1 < y.1 <;>
        simp only [nativeProfileForceTaggedRow, List.map_cons, nativeProfileRelabelAtom, rowValue,
          nativeProfileRowMeans, List.filterMap_cons, nativeProfileForceCenterAtom,
            literalAdjEdges, ht,
          reduceIte, List.prod_cons] at hh ⊢ <;> simp only [ht, reduceIte] at hxy <;>
        rw [hxy, hh] <;> ring

private theorem force_row_mean_projection (r : Row (Fin 4 × Fin 4)) :
    nativeProfileRowMeans (nativeProfileForceTaggedRow r) =
      (nativeProfileRowMeans r).map nativeProfileForceOccurrenceTag := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | mean x =>
      change nativeProfileForceOccurrenceTag x :: nativeProfileRowMeans
        (nativeProfileForceTaggedRow r) =
        nativeProfileForceOccurrenceTag x :: (nativeProfileRowMeans r).map
          nativeProfileForceOccurrenceTag
      rw [ih]
    | pair _ _ _ => exact ih

private theorem force_center_mean_mem (r : Row (Fin 4 × Fin 4)) (i : Fin 4) :
    Atom.mean i ∈ r.map nativeProfileForceCenterAtom ↔
      i ∈ (nativeProfileRowMeans r).map Prod.fst := by
  induction r with
  | nil => simp [nativeProfileRowMeans]
  | cons a r ih =>
    cases a <;>
      simp [nativeProfileForceCenterAtom, nativeProfileRelabelAtom,
        nativeProfileRowMeans] at ih ⊢ <;>
      simp [ih]

/-- For each actual selected row, the weighted Wick evaluation is the
product of one mean and three neighbor supplies per center, with one
covariance factor per original K4 edge. The result is for arbitrary
native tagged scalar arrays, hence keeps every transformed dependency. -/
theorem nativeProfile_force_recipient_row_factor
    (ρ : NativeProfileForceRecipients) (μ : Fin 4 × Bool → ℝ)
    (C : Color → (Fin 4 × Bool) → (Fin 4 × Bool) → ℝ)
    (hSymm : ∀ x y, C .adjacency x y = C .adjacency y x) :
    rowValue μ C (nativeProfileForceTaggedRow (nativeProfileForceRecipientEquiv ρ).val) =
      (∏ i : Fin 4, μ (nativeProfileRecipientTag ρ i i)) *
      ∏ e : Fin 6, C .adjacency (nativeProfileRecipientTag ρ (edgeStart e) (edgeEnd e))
        (nativeProfileRecipientTag ρ (edgeEnd e) (edgeStart e)) := by
  let s := nativeProfileForceRecipientEquiv ρ
  let r := s.val
  let M (i : Fin 4) := μ (nativeProfileRecipientTag ρ i i)
  let E (e : Fin 4 × Fin 4) := C .adjacency (nativeProfileRecipientTag ρ e.1 e.2)
    (nativeProfileRecipientTag ρ e.2 e.1)
  have hND := (coloredRows_preserve_occurrences s.property.1).nodup_iff.mpr
    nativeProfile_force_occurrence_nodup
  have hAgree : nativeProfileRowPartner r = nativeProfileRecipientPartner ρ :=
    nativeProfile_force_recipient_equiv_partner ρ
  have hD (x y : Fin 4 × Fin 4) (h : nativeProfileRecipientPartner ρ x = y) :
      nativeProfileForceOccurrenceTag x = nativeProfileRecipientTag ρ x.1 y.1 := by
    have he : ρ x.1 x.2 = y.1 := congrArg Prod.fst h
    have hk : (ρ x.1).symm y.1 = x.2 := (ρ x.1).symm_apply_eq.mpr he.symm
    unfold nativeProfileRecipientTag
    rw [hk]
  have hm (x) (hx : Atom.mean x ∈ r) : μ (nativeProfileForceOccurrenceTag x) = M x.1 := by
    have hP := nativeProfile_row_partner_atom_readback r hND _ hx
    rw [hAgree] at hP
    exact congrArg μ (hD x x hP)
  have hp (k x y) (h : Atom.pair k x y ∈ r) : k = .adjacency ∧
      C k (nativeProfileForceOccurrenceTag x) (nativeProfileForceOccurrenceTag y) =
        E (if x.1 < y.1 then (x.1, y.1) else (y.1, x.1)) := by
    obtain rfl := s.property.2.2.2 k x y h
    have hP := nativeProfile_row_partner_atom_readback r hND _ h
    rw [hAgree] at hP
    refine ⟨rfl, ?_⟩
    rw [hD x y hP.1, hD y x hP.2]
    by_cases he : x.1 < y.1
    · simp [he, E]
    · simpa [he, E] using
        hSymm (nativeProfileRecipientTag ρ x.1 y.1)
          (nativeProfileRecipientTag ρ y.1 x.1)
  have hR := recipient_row_factor_induction μ C M E r hm hp
  have hMent (i) : i ∈ (nativeProfileRowMeans r).map Prod.fst :=
    (force_center_mean_mem r i).mp (s.property.2.2.1 i)
  have hMS : List.finRange 4 ⊆ (nativeProfileRowMeans r).map Prod.fst := fun i _ ↦ hMent i
  have hMlen : 4 ≤ (nativeProfileRowMeans r).length := by
    simpa only [List.length_map, List.length_finRange] using
      List.Nodup.length_le_of_subset (List.nodup_finRange 4) hMS
  have hTagged : nativeProfileForceTaggedRow r ∈ coloredRows
      (tupleLegs (fun _ : Fin 4 ↦ VertexKind.force)).length (tupleLegs (fun _ : Fin 4 ↦
        VertexKind.force)) := by
    rw [nativeProfile_force_coloredRows_lift]
    exact List.mem_map.mpr ⟨r, s.property.1, rfl⟩
  have hCenters : (nativeProfileForceTaggedRow r).map nativeProfileCenterAtom = r.map
    nativeProfileForceCenterAtom := by
    rw [nativeProfileForceTaggedRow, List.map_map]
    apply List.map_congr_left
    intro a _
    cases a <;> rfl
  have hCap := nativeProfile_tagged_K4_probe_capacity (nativeProfileForceTaggedRow r)
    (tupleLegs (fun _ : Fin 4 ↦ VertexKind.force)) hTagged
    (hCenters.symm ▸ s.property.2.1) (by decide)
    (by simpa only [force_row_mean_projection, List.length_map] using hMlen)
  have hMP : ((nativeProfileRowMeans r).map Prod.fst).Perm (List.finRange 4) :=
    ((List.subperm_of_subset (List.nodup_finRange 4) hMS).perm_of_length_le (by
      simpa only [List.length_map, List.length_finRange, force_row_mean_projection] using
        hCap.1.le)).symm
  have hEP : (literalAdjEdges (r.map nativeProfileForceCenterAtom)).Perm
      (List.ofFn (fun e : Fin 6 ↦ (edgeStart e, edgeEnd e))) :=
    (hCenters ▸ hCap.2.2.1).trans (by decide)
  have hmP := (hMP.map M).prod_eq
  have heP := (hEP.map E).prod_eq
  rw [List.map_map, Function.comp_def, ← List.ofFn_eq_map, List.prod_ofFn] at hmP
  rw [List.map_ofFn, List.prod_ofFn] at heP
  change rowValue μ C (nativeProfileForceTaggedRow r) = _
  rw [hR, hmP, heP]
  rfl

end C173.Call47
