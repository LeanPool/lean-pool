/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplaySupportBound
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueChunks
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonCard

/-! Count the nonpentagon keys of a checked residual. An exact coefficient
replay with canonical support needs to materialize zero rows only for P5. -/

@[expose] public section

namespace EN.Certificate

/-- Every nonzero coefficient belongs to a canonical pattern. -/
def ReplayCanonicalSupport (rows : ReplayTerms) : Prop :=
  ∀ k, sparseCoefficient k rows ≠ 0 → ∃ K : Pattern, serialize K = k

theorem replayCoefficient_zero_of_absent (rows : ReplayTerms) (k : PatternKey)
    (h : k ∉ rows.map Prod.fst) : sparseCoefficient k rows = 0 := by
  unfold sparseCoefficient
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact ite_eq_right fun he => h (List.mem_map.mpr ⟨a, ha, he⟩)

theorem ReplayCanonicalSupport.of_rows (rows : ReplayTerms)
    (h : ∀ k ∈ rows.map Prod.fst, ∃ K : Pattern, serialize K = k) : ReplayCanonicalSupport rows
      := by
  intro k hk
  by_contra hn
  apply hk
  exact replayCoefficient_zero_of_absent rows k (fun hm => hn (h k hm))

theorem ReplayCanonicalSupport.of_eq {rows other : ReplayTerms}
    (h : ReplayCanonicalSupport rows) (he : ReplayCoefficientsEq rows other) :
      ReplayCanonicalSupport other :=
  fun k hk => h k (he k ▸ hk)

theorem ReplayCanonicalSupport.append {rows other : ReplayTerms}
    (h : ReplayCanonicalSupport rows) (ho : ReplayCanonicalSupport other) :
    ReplayCanonicalSupport (rows ++ other) := by
  intro k hk
  rw [sparseCoefficient, List.map_append, List.sum_append] at hk
  change sparseCoefficient k rows + sparseCoefficient k other ≠ 0 at hk
  by_cases hr : sparseCoefficient k rows = 0
  · exact ho k fun hv => hk (by simp only [hr, hv, add_zero])
  · exact h k hr

theorem ReplayCanonicalSupport.scale {rows : ReplayTerms} (h : ReplayCanonicalSupport rows) (q :
    ℚ) :
    ReplayCanonicalSupport (scaleReplayTerms q rows) := by
  intro k hk
  rw [scaleReplayTerms, sparseCoefficient_scale] at hk
  exact h k fun hz => hk (by rw [hz, mul_zero])

private theorem sparseCoefficient_eq_of_unique (rows : ReplayTerms) (k : PatternKey) (q : ℚ)
    (hd : (rows.map Prod.fst).Nodup) (hm : (k, q) ∈ rows) : sparseCoefficient k rows = q := by
  induction rows with
  | nil => simp at hm
  | cons x xs ih =>
    have he := List.nodup_cons.mp (List.map_cons ▸ hd)
    rcases List.mem_cons.mp hm with h | h
    · subst x
      have hzero := replayCoefficient_zero_of_absent xs k he.1
      simp only [sparseCoefficient, List.map_cons, List.sum_cons] at hzero ⊢
      simp only [hzero, add_zero, ite_true]
    · have hn : x.1 ≠ k := fun hx => he.1 (List.mem_map.mpr ⟨(k, q), h, hx.symm⟩)
      simpa only [sparseCoefficient, List.map_cons, List.sum_cons, ite_eq_right hn, zero_add]
        using ih he.2 h

private theorem residualKey_of_mem (rows : ReplayTerms) (hc : ReplayCanonicalSupport rows)
    (hd : (rows.map Prod.fst).Nodup) (hz : ∀ row ∈ rows, row.2 ≠ 0)
    (hs : replayResidualOK ReplayPentagon.isPentagon rows = true)
    (key : PatternKey) (hm : key ∈ rows.map Prod.fst) : ∃ P ∉ P5, serialize P = key := by
  obtain ⟨⟨k, q⟩, hq, he⟩ := (List.mem_map (f := @Prod.fst PatternKey ℚ)).mp hm
  change k = key at he
  subst k
  have hqz := hz (key, q) hq
  have nz : sparseCoefficient key rows ≠ 0 := by
    rw [sparseCoefficient_eq_of_unique rows key q hd hq]
    exact hqz
  obtain ⟨P, rfl⟩ := hc key nz
  refine ⟨P, ?_, rfl⟩
  intro hp
  have sign := List.all_eq_true.mp hs (serialize P, q) hq
  simp only [(ReplayPentagon.isPentagon_iff P).mpr hp, ite_true, beq_iff_eq] at sign
  exact hqz sign

private theorem pentagonCatalogue_valid {n : Fin 6} (C : ReplayCatalogue n)
    (masks : List (ActiveMask n)) (hm : masks ⊆ C.masks)
    (k : PatternKey) (hk : k ∈ compactPentagonCatalogue masks) : ∃ P : Pattern, serialize P = k
      := by
  obtain ⟨m, hmem, hkey⟩ := List.mem_flatMap.mp hk
  exact compactCatalogue_sound C k (List.mem_flatMap.mpr ⟨m, hm hmem, (List.mem_filter.mp hkey).1⟩)

private theorem pentagonKeys_in_catalogue : ReplayPentagon.keys ⊆ ReplayCompact.allKeys := by
  intro k hk
  suffices ∃ P : Pattern, serialize P = k by
    obtain ⟨P, rfl⟩ := this
    exact ReplayCompact.allKeys_complete P
  unfold ReplayPentagon.keys at hk
  simp only [List.mem_append] at hk
  rcases hk with h | h | h | h | h | h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon2.catalogue ReplayPentagon.Pentagon2.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon2.masks_eq ▸ hm)).1) k h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon3.catalogue ReplayPentagon.Pentagon3.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon3.masks_eq ▸ hm)).1) k h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon4.catalogue ReplayPentagon.Pentagon4.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon4.masks_eq ▸ hm)).1) k h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon5.catalogue ReplayPentagon.Pentagon5.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon5.masks_eq ▸ hm)).1) k h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon6.catalogue ReplayPentagon.Pentagon6.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon6.masks_eq ▸ hm)).1) k h
  · exact pentagonCatalogue_valid ReplayPentagon.Pentagon7.catalogue ReplayPentagon.Pentagon7.masks
      (fun _ hm => (List.mem_filter.mp (ReplayPentagon.Pentagon7.masks_eq ▸ hm)).1) k h

private def nonpentagonKeys : Finset PatternKey :=
  ReplayCompact.allKeys.toFinset \ ReplayPentagon.keys.toFinset

private theorem mem_nonpentagonKeys (K : Pattern) (hK : K ∉ P5) : serialize K ∈ nonpentagonKeys :=
  Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (ReplayCompact.allKeys_complete K),
    fun h => hK ((ReplayPentagon.mem_keys K).mp (List.mem_toFinset.mp h))⟩

private theorem nonpentagonKeys_card : nonpentagonKeys.card = 47644 := by
  have hs : ReplayPentagon.keys.toFinset ⊆ ReplayCompact.allKeys.toFinset :=
    fun _ h => List.mem_toFinset.mpr (pentagonKeys_in_catalogue (List.mem_toFinset.mp h))
  rw [nonpentagonKeys, Finset.card_sdiff_of_subset hs,
    List.toFinset_card_of_nodup ReplayCompact.allKeys_nodup,
    List.toFinset_card_of_nodup ReplayPentagon.keys_nodup,
    ReplayCompact.allKeys_count, ReplayPentagon.count]

/-- A residual consisting of 47,644 distinct nonzero canonical keys with
checked signs contains every nonpentagon pattern. -/
theorem residualCoversNonpentagon (rows : ReplayTerms) (hc : ReplayCanonicalSupport rows)
    (hd : (rows.map Prod.fst).Nodup) (hn : rows.length = 47644)
    (hz : ∀ row ∈ rows, row.2 ≠ 0) (hs : replayResidualOK ReplayPentagon.isPentagon rows = true)
    (K : Pattern) (hK : K ∉ P5) : serialize K ∈ rows.map Prod.fst := by
  let observed : Finset PatternKey := (rows.map Prod.fst).toFinset
  have hsubset : observed ⊆ nonpentagonKeys := by
    intro key hkey
    have hm : key ∈ rows.map Prod.fst := List.mem_toFinset.mp hkey
    obtain ⟨P, hp, rfl⟩ := residualKey_of_mem rows hc hd hz hs key hm
    exact mem_nonpentagonKeys P hp
  have hpart : observed.card = 47644 := by
    rw [show observed = (rows.map Prod.fst).toFinset from rfl, List.toFinset_card_of_nodup hd,
      List.length_map, hn]
  have heq : observed = nonpentagonKeys :=
    Finset.eq_of_subset_of_card_le hsubset (nonpentagonKeys_card.trans hpart.symm).le
  have hk := mem_nonpentagonKeys K hK
  rw [← heq] at hk
  exact List.mem_toFinset.mp hk

/-- Insert the zero residual coefficients on P5. The exact coefficient
identity is unaffected by these entries. -/
def fillPentagonResidual (rows : ReplayTerms) : ReplayTerms :=
  rows ++ zeroReplayRows ReplayPentagon.keys

theorem fillPentagonResidual_eq (rows : ReplayTerms) :
    ReplayCoefficientsEq rows (fillPentagonResidual rows) := by
  intro k
  unfold fillPentagonResidual
  simp only [sparseCoefficient, List.map_append, List.sum_append]
  change sparseCoefficient k rows = sparseCoefficient k rows +
    sparseCoefficient k (zeroReplayRows ReplayPentagon.keys)
  rw [zeroReplayRows_coefficient, add_zero]

theorem fillPentagonResidual_cover (rows : ReplayTerms) (hc : ReplayCanonicalSupport rows)
    (hd : (rows.map Prod.fst).Nodup) (hn : rows.length = 47644)
    (hz : ∀ row ∈ rows, row.2 ≠ 0) (hs : replayResidualOK ReplayPentagon.isPentagon rows = true)
    (K : Pattern) : serialize K ∈ (fillPentagonResidual rows).map Prod.fst := by
  rw [fillPentagonResidual, List.map_append, replayZeroRows_keys]
  by_cases hk : K ∈ P5
  · exact List.mem_append_right _ ((ReplayPentagon.mem_keys K).mpr hk)
  · exact List.mem_append_left _ (residualCoversNonpentagon rows hc hd hn hz hs K hk)

theorem fillPentagonResidual_signs (rows : ReplayTerms)
    (hs : replayResidualOK ReplayPentagon.isPentagon rows = true) :
    replayResidualOK ReplayPentagon.isPentagon (fillPentagonResidual rows) = true := by
  rw [fillPentagonResidual, replayResidualOK_append, hs, Bool.true_and]
  exact List.all_eq_true.mpr fun row hr => by
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hr
    have hp := (pentagonKeys_in_catalogue hk)
    obtain ⟨K, rfl⟩ := ReplayCompact.allKeys_sound _ hp
    have hK := (ReplayPentagon.isPentagon_iff K).mpr ((ReplayPentagon.mem_keys K).mp hk)
    change (if ReplayPentagon.isPentagon (serialize K) then (0 : ℚ) == 0
      else decide (0 ≤ -strictSlack)) = true
    rw [hK]
    rfl

theorem fillPentagonResidual_count (rows : ReplayTerms) (hn : rows.length = 47644) :
    (fillPentagonResidual rows).length = 47903 := by
  simp [fillPentagonResidual, zeroReplayRows, hn, ReplayPentagon.count]

/-- Remove zero rows before checking coverage by cardinality. -/
def nonzeroReplayRows (rows : ReplayTerms) : ReplayTerms :=
  rows.filter fun row => row.2 != 0

theorem nonzeroReplayRows_eq (rows : ReplayTerms) :
    ReplayCoefficientsEq rows (nonzeroReplayRows rows) := by
  intro k
  unfold nonzeroReplayRows
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    unfold sparseCoefficient at ih
    by_cases h : row.2 = 0 <;> simp [h, sparseCoefficient, ih]

theorem nonzeroReplayRows_length (rows : ReplayTerms) :
    (nonzeroReplayRows rows).length = rows.length - rows.countP (fun row => row.2 == 0) := by
  have h := List.length_eq_length_filter_add (l := rows) (fun row => row.2 == 0)
  rw [← List.countP_eq_length_filter] at h
  change rows.length = rows.countP (fun row => row.2 == 0) + (nonzeroReplayRows rows).length at h
  omega

theorem nonzeroReplayRows_signs (rows : ReplayTerms)
    (h : replayResidualOK ReplayPentagon.isPentagon rows = true) :
    replayResidualOK ReplayPentagon.isPentagon (nonzeroReplayRows rows) = true := by
  apply List.all_eq_true.mpr
  intro row hr
  exact List.all_eq_true.mp h row (List.mem_filter.mp hr).1

theorem nonzeroReplayRows_nodup (rows : ReplayTerms) (h : (rows.map Prod.fst).Nodup) :
    ((nonzeroReplayRows rows).map Prod.fst).Nodup :=
  ((List.filter_sublist : List.Sublist (nonzeroReplayRows rows) rows).map Prod.fst).nodup h

/-- At a chunk boundary, only the two adjacent keys need comparison. -/
def replayKeyBoundary (left right : List PatternKey) : Bool :=
  match left.getLast?, right.head? with
  | some a, some b => decide (replayPatternOrderKey b < replayPatternOrderKey a)
  | _, _ => true

theorem replayKeysDescending_append (left right : List PatternKey)
    (hl : replayKeysDescending left = true) (hr : replayKeysDescending right = true)
    (hb : replayKeyBoundary left right = true) :
    replayKeysDescending (left ++ right) = true := by
  induction left with
  | nil => exact hr
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases right with
      | nil => rfl
      | cons b tail =>
        exact Bool.and_eq_true_iff.mpr ⟨hb, hr⟩
    | cons b tail =>
      have h := Bool.and_eq_true_iff.mp hl
      have htail := ih h.2 (by simpa only [replayKeyBoundary, List.getLast?_cons_cons] using hb)
      exact Bool.and_eq_true_iff.mpr ⟨h.1, htail⟩

/-- Complete a checked sparse residual by adjoining the pentagon zeros. -/
theorem replaySparseResidual_certificate
    (rows : ReplayTerms) (hc : ReplayCanonicalSupport rows)
    (hd : ((nonzeroReplayRows rows).map Prod.fst).Nodup)
    (hn : (nonzeroReplayRows rows).length = 47644)
    (hs : replayResidualOK ReplayPentagon.isPentagon (nonzeroReplayRows rows) = true) :
    ∃ residual, ReplayCoefficientsEq rows residual ∧
      (∀ K : Pattern, serialize K ∈ residual.map Prod.fst) ∧
      replayResidualOK ReplayPentagon.isPentagon residual = true := by
  let nonzero := nonzeroReplayRows rows
  have he := nonzeroReplayRows_eq rows
  have hcanon : ReplayCanonicalSupport nonzero := hc.of_eq he
  have hz : ∀ row ∈ nonzero, row.2 ≠ 0 := by
    intro row hrow
    simpa [nonzeroReplayRows] using (List.mem_filter.mp hrow).2
  exact ⟨fillPentagonResidual nonzero, he.trans (fillPentagonResidual_eq nonzero),
    fillPentagonResidual_cover nonzero hcanon hd hn hz hs,
    fillPentagonResidual_signs nonzero hs⟩

/-- A checked sparse residual supplies the bounds at every pattern key. -/
theorem replaySparseResidual_bounds
    (rows : ReplayTerms) (hc : ReplayCanonicalSupport rows)
    (hd : ((nonzeroReplayRows rows).map Prod.fst).Nodup)
    (hn : (nonzeroReplayRows rows).length = 47644)
    (hs : replayResidualOK ReplayPentagon.isPentagon (nonzeroReplayRows rows) = true) :
    (∀ K ∈ P5, coefficient (replayTermsTable rows) K = 0) ∧
      (∀ K ∉ P5, coefficient (replayTermsTable rows) K ≤ -strictSlack) := by
  obtain ⟨residual, he, hcover, hsigns⟩ := replaySparseResidual_certificate rows hc hd hn hs
  obtain ⟨hp5, hslack⟩ := replayResidualOK_coeffBounds residual hcover hsigns
  have hcoeff (K : Pattern) :
      coefficient (replayTermsTable rows) K =
        coefficient (replayTermsTable residual) K := by
    simp only [coefficient_replayTermsTable]
    exact he (serialize K)
  exact ⟨fun K hK => (hcoeff K).trans (hp5 K hK),
    fun K hK => (hcoeff K).trans_le (hslack K hK)⟩

end EN.Certificate
