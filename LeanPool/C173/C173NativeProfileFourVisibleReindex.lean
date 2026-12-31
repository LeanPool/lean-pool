/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceRecipientEquivalence
public import LeanPool.C173.C173NativeProfileForceRecipientMultiplicity
public import LeanPool.C173.C173NativeProfileFourRowClock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exact reindex of the original surviving tagged four-force Wick sum -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace C173.Call47

open Call35 Call40 Call41

/-- Projection of the original distinct occurrences to native flags
for scalar row evaluation, retaining repeated flag labels. -/
def nativeProfileForceTaggedRow (r : Row (Fin 4 × Fin 4)) : Row (Fin 4 × Bool) :=
  r.map (nativeProfileRelabelAtom nativeProfileForceOccurrenceTag)

/-- The original selected rows that can be seen by four disjoint probes. -/
def nativeProfileFourVisibleTagged (r : Row (Fin 4 × Bool)) : Prop :=
  literalK4 (r.map nativeProfileCenterAtom) ∧ 4 ≤ (nativeProfileRowOccupied r).card

private theorem force_tagged_center (r : Row (Fin 4 × Fin 4)) :
    (nativeProfileForceTaggedRow r).map nativeProfileCenterAtom = r.map
      nativeProfileForceCenterAtom := by
  rw [nativeProfileForceTaggedRow, List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

private theorem force_tagged_mean_membership (r : Row (Fin 4 × Fin 4)) (i : Fin 4) :
    Atom.mean i ∈ r.map nativeProfileForceCenterAtom ↔ i ∈ nativeProfileRowOccupied
      (nativeProfileForceTaggedRow r) := by
  rw [nativeProfileRowOccupied, List.mem_toFinset]
  induction r with
  | nil => simp [nativeProfileForceTaggedRow, nativeProfileRowMeans]
  | cons a r ih =>
    cases a <;>
      simp [nativeProfileForceTaggedRow, nativeProfileForceCenterAtom, nativeProfileRelabelAtom,
        nativeProfileForceOccurrenceTag, nativeProfileRowMeans] at ih ⊢ <;> simp [ih]

private theorem force_visible_exact (r : Row (Fin 4 × Fin 4)) (hr : r ∈ nativeProfileForceRows) :
    nativeProfileFourVisibleTagged (nativeProfileForceTaggedRow r) ↔
      literalK4 (r.map nativeProfileForceCenterAtom) ∧
      (∀ i, Atom.mean i ∈ r.map nativeProfileForceCenterAtom) ∧
      (∀ k x y, Atom.pair k x y ∈ r → k = .adjacency) := by
  let tag := nativeProfileForceTaggedRow r
  let kind : Fin 4 → VertexKind := fun _ ↦ .force
  have hTags : tag ∈ coloredRows (tupleLegs kind).length (tupleLegs kind) := by
    rw [nativeProfile_force_coloredRows_lift]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  constructor
  · rintro ⟨hK, hOcc⟩
    have hFull : nativeProfileRowOccupied tag = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact Nat.le_antisymm (by simpa only [Fintype.card_fin] using
        (nativeProfileRowOccupied tag).card_le_univ) hOcc
    have hMeans : 4 ≤ (nativeProfileRowMeans tag).length := hOcc.trans
      (by simpa only [nativeProfileRowOccupied, List.length_map] using
        List.toFinset_card_le ((nativeProfileRowMeans tag).map Prod.fst))
    have hAll := nativeProfile_tagged_K4_probe_capacity tag (tupleLegs kind) hTags hK
      (by decide) hMeans
    refine ⟨(force_tagged_center r) ▸ hK, fun i ↦ (force_tagged_mean_membership r i).mpr
      (hFull.symm ▸ Finset.mem_univ i), ?_⟩
    intro k x y he
    exact hAll.2.2.2 k (nativeProfileForceOccurrenceTag x) (nativeProfileForceOccurrenceTag y)
      (List.mem_map.mpr ⟨_, he, rfl⟩)
  · rintro ⟨hK, hM, _⟩
    have hf : nativeProfileRowOccupied tag = Finset.univ := Finset.eq_univ_iff_forall.mpr
      (fun i ↦ (force_tagged_mean_membership r i).mp (hM i))
    exact ⟨(force_tagged_center r).symm ▸ hK, by rw [hf, Finset.card_univ, Fintype.card_fin]⟩

private theorem profile_sumRows_nodup {A : Type} [DecidableEq A] (V : A → ℝ)
    (raw : List A) (h : raw.Nodup) :
    sumRows V raw = ∑ r ∈ raw.toFinset, V r := by
  induction raw with
  | nil => simp [sumRows]
  | cons a l ih =>
    have ha : a ∉ l.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp h).1
    rw [List.toFinset_cons, Finset.sum_insert ha]
    change V a + sumRows V l = _
    rw [ih h.tail]

/-- The full original tagged sum restricted only by native K4 selection
and measured four-slot visibility is exactly a finite sum over physical
recipient arrays, with each original occurrence counted once.
The row weight may depend arbitrarily on the original transformed flags. -/
theorem nativeProfile_four_visible_tagged_reindex
    (F : Row (Fin 4 × Bool) → ℝ) :
    let kind : Fin 4 → VertexKind := fun _ ↦ .force
    let xs := tupleLegs kind
    sumRows F ((coloredRows xs.length xs).filter (fun r ↦
      @decide (nativeProfileFourVisibleTagged r) (Classical.propDecidable _))) =
      ∑ ρ : NativeProfileForceRecipients, F (nativeProfileForceTaggedRow
        (nativeProfileForceRecipientEquiv ρ).val) := by
  classical
  dsimp only
  rw [nativeProfile_force_coloredRows_lift, List.filter_map]
  let admittedRow (r : Row (Fin 4 × Fin 4)) := @decide
    (nativeProfileFourVisibleTagged (nativeProfileForceTaggedRow r)) (Classical.propDecidable _)
  let raw := nativeProfileForceRows.filter admittedRow
  let V (r : Row (Fin 4 × Fin 4)) := F (nativeProfileForceTaggedRow r)
  change sumRows F (raw.map nativeProfileForceTaggedRow) = _
  have hMem (r : Row (Fin 4 × Fin 4)) :
      r ∈ raw ↔ r ∈ nativeProfileForceRows ∧
        literalK4 (r.map nativeProfileForceCenterAtom) ∧
        (∀ i, Atom.mean i ∈ r.map nativeProfileForceCenterAtom) ∧
        (∀ k x y, Atom.pair k x y ∈ r → k = .adjacency) := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨hr, hOK⟩
      exact ⟨hr, (force_visible_exact r hr).mp (of_decide_eq_true hOK)⟩
    · rintro ⟨hr, hOK⟩
      exact ⟨hr, decide_eq_true ((force_visible_exact r hr).mpr hOK)⟩
  have hND : raw.Nodup := by
    apply List.nodup_iff_count_eq_one.mpr
    intro r hr
    have hc := nativeProfile_force_selected_count ⟨r, (hMem r).mp hr⟩
    have hFil := List.count_filter (l := nativeProfileForceRows) (a := r) (p := admittedRow)
      (List.mem_filter.mp hr).2
    exact hFil.trans hc
  let : Fintype NativeProfileForceSelectedRow := Fintype.ofEquiv _
    nativeProfileForceRecipientEquiv
  change sumRows F (raw.map nativeProfileForceTaggedRow) = _
  calc
    _ = sumRows V raw := by simp only [sumRows, List.map_map, V, Function.comp_def]
    _ = ∑ r ∈ raw.toFinset, V r := profile_sumRows_nodup V raw hND
    _ = ∑ r : NativeProfileForceSelectedRow, V r.val := by
      exact (Finset.sum_subtype raw.toFinset (fun r ↦ (List.mem_toFinset).trans (hMem r)) V)
    _ = _ := (nativeProfileForceRecipientEquiv.sum_comp (fun r ↦ V r.val)).symm

end C173.Call47
