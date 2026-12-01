/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CommonCubeBodyAdjacency
public import LeanPool.BurnsideX.Proof.Semicanonical.CommonFaceReferenceRow
public import LeanPool.BurnsideX.ART.Semicanonical.DirectionalProfileMinima

/-! # The actual initial reference row is still minimal after rebasing -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- A weak row minimum at one column is a weak row minimum at every
column of an additive rectangle. No convention for a tied bit is needed. -/
theorem rational_rectangle_weak_row_minimum_at_all_columns
    (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (b sample : Bool) (hmin : cost b sample ≤ cost (!b) sample) (right : Bool) :
    cost b right ≤ cost (!b) right := by
  have hrect := rational_rectangle_about_reference cost hrectangle b right (!b) sample
  linarith only [hmin, hrect]

/-- Two possibly differently named weak minima give the same actual row
values, even when a rebase changes the original-side tie preference. -/
theorem rational_rectangle_row_values_eq_of_weak_minima
    (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (b c sample otherSample : Bool)
    (hb : cost b sample ≤ cost (!b) sample)
    (hc : cost c otherSample ≤ cost (!c) otherSample) :
    ∀ right, cost b right = cost c right := by
  intro right
  by_cases heq : b = c
  · rw [heq]
  · have hopposite : c = !b := by
      cases b <;> cases c
      · exact False.elim (heq rfl)
      · rfl
      · rfl
      · exact False.elim (heq rfl)
    have hb' := rational_rectangle_weak_row_minimum_at_all_columns cost hrectangle b sample hb right
    have hc' := rational_rectangle_weak_row_minimum_at_all_columns cost hrectangle c otherSample
        hc right
    rw [hopposite, Bool.not_not] at hc'
    rw [hopposite]
    exact le_antisymm hb' hc'

/-- Read the actual previous-neighbour toggle at an arbitrary mask.
The other neighbour and the own choice retain their original mask bits. -/
theorem rank_certification_measure_after_previous_mask_toggle {m n N : ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {lengths : Fin N → ℕ} {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (S : Finset (Fin N)) (anchor first : Fin N) (hcover : anchor ⋖ first)
    (reference : Bool × Bool) (own : Bool)
    (hown : first ∈ S ↔ own = true)
    (hleft : ∀ k, k ⋖ first → (k ∈ S ↔ reference.1 = true))
    (hright : ∀ k, first ⋖ k → (k ∈ S ↔ reference.2 = true)) :
    ((signedOcc (if anchor ∈ S then S.erase anchor else insert anchor S) first).2.1.length : ℚ) /
      (lengths first : ℚ) = cost first (!reference.1) own reference.2 := by
  classical
  let S' := if anchor ∈ S then S.erase anchor else insert anchor S
  have hkeep (k : Fin N) (hk : k ≠ anchor) : k ∈ S' ↔ k ∈ S := by
    by_cases ha : anchor ∈ S <;> simp [S', ha, hk]
  have hleft' : ∀ k, k ⋖ first → (k ∈ S' ↔ !reference.1 = true) := by
    intro k hk
    have heq : k = anchor := hk.unique_left hcover
    subst k
    have hbit := hleft anchor hcover
    by_cases ha : anchor ∈ S
    · have htrue : reference.1 = true := hbit.mp ha
      simp [S', ha, htrue]
    · have hfalse : reference.1 = false := by
        cases hb : reference.1
        · rfl
        · exact False.elim (ha (hbit.mpr hb))
      simp [S', ha, hfalse]
  exact rank_certification_measure_of_mask hTables S' first
    (!reference.1) own reference.2
    ((hkeep _ (ne_of_gt hcover.lt)).trans hown) hleft'
    (fun k hk => (hkeep k (ne_of_gt (hcover.lt.trans hk.lt))).trans (hright k hk))

/-- Matching the two actual anchor-toggle faces transfers weak initial
minimality. The right bit is read from the actual new mask and may be either
orientation, so this remains valid with a born or omitted next label. -/
theorem exists_rank_common_initial_minimizing_reference {m n N M K : ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (hNew : Function.Injective newIndex)
    (hMarks : ∀ (T : Finset (Fin K)) (k : Fin K),
      signedOcc (T.image oldIndex) (oldIndex k) =
        otherSignedOcc (baseNew ∆ T.image newIndex) (newIndex k))
    (hPeriods : ∀ k, lengths (oldIndex k) = otherLengths (newIndex k))
    (hTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc otherCost)
    (T : Finset (Fin K)) (anchor first : Fin K)
    (hcover : newIndex anchor ⋖ newIndex first) (own : Bool)
    (hown : newIndex first ∈ baseNew ∆ T.image newIndex ↔ own = true)
    (hmin : ((signedOcc (T.image oldIndex) (oldIndex first)).2.1.length : ℚ) /
        (lengths (oldIndex first) : ℚ) ≤
      ((signedOcc ((if anchor ∈ T then T.erase anchor else insert anchor T).image oldIndex)
        (oldIndex first)).2.1.length : ℚ) / (lengths (oldIndex first) : ℚ)) :
    ∃ reference : Bool × Bool,
      (∀ k, k ⋖ newIndex first → (k ∈ baseNew ∆ T.image newIndex ↔ reference.1 = true)) ∧
      (∀ k, newIndex first ⋖ k → (k ∈ baseNew ∆ T.image newIndex ↔ reference.2 = true)) ∧
      ∀ right, otherCost (newIndex first) reference.1 own right ≤
        otherCost (newIndex first) (!reference.1) own right := by
  classical
  let S := baseNew ∆ T.image newIndex
  let S' := if newIndex anchor ∈ S then S.erase (newIndex anchor) else insert (newIndex anchor) S
  obtain ⟨reference, hleft, hright, _hrow⟩ := exists_rank_certification_mask_reference_row hTables
      S (newIndex first)
  have hvalue := rank_certification_measure_of_mask hTables S (newIndex first)
    reference.1 own reference.2 hown hleft hright
  have hturned := rank_certification_measure_after_previous_mask_toggle hTables S
    (newIndex anchor) (newIndex first) hcover reference own hown hleft hright
  have hratio (U : Finset (Fin K)) :
      ((signedOcc (U.image oldIndex) (oldIndex first)).2.1.length : ℚ) /
        (lengths (oldIndex first) : ℚ) =
      ((otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex first)).2.1.length : ℚ) /
        (otherLengths (newIndex first) : ℚ) := by rw [hMarks, hPeriods]
  have hnewMin : otherCost (newIndex first) reference.1 own reference.2 ≤
      otherCost (newIndex first) (!reference.1) own reference.2 := by
    rw [← hvalue, ← hturned]
    rw [← hratio T]
    have htoggle := rebased_image_toggle_eq_toggle newIndex hNew baseNew T anchor
    change baseNew ∆ (if anchor ∈ T then T.erase anchor else insert anchor T).image newIndex =
        S' at htoggle
    dsimp only [S'] at htoggle
    rw [← htoggle, ← hratio]
    exact hmin
  refine ⟨reference, hleft, hright, ?_⟩
  exact rational_rectangle_weak_row_minimum_at_all_columns
    (fun l right => otherCost (newIndex first) l own right) (hTables.rectangle _ own)
    reference.1 reference.2 hnewMin

end BurnsideX.Proof
