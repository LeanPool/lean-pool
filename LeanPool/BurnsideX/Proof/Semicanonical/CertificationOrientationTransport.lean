/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationRebaseRows

/-! # Transporting a low scan prefix under changes of side orientation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reindex either neighbour axis of an additive rectangle and reapply
the original-side initial rule. Its selected values agree at all physical
right-neighbour choices, including when the anchor is tied. -/
theorem rational_rectangle_initial_values_eq_after_side_reindexing
    (cost otherCost : Bool → Bool → ℚ) (flipLeft flipRight b c sample otherSample : Bool)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (hreindex : ∀ l right, otherCost l right =
      cost (if flipLeft then !l else l) (if flipRight then !right else right))
    (hb : cost b sample ≤ cost (!b) sample ∧
      (cost b sample = cost (!b) sample → b = false))
    (hc : otherCost c otherSample ≤ otherCost (!c) otherSample ∧
      (otherCost c otherSample = otherCost (!c) otherSample → c = false)) :
    ∀ right, otherCost c right = cost b (if flipRight then !right else right) := by
  cases hflip : flipLeft with
  | false =>
    have hc' : cost c (if flipRight then !otherSample else otherSample) ≤
        cost (!c) (if flipRight then !otherSample else otherSample) ∧
        (cost c (if flipRight then !otherSample else otherSample) =
          cost (!c) (if flipRight then !otherSample else otherSample) → c = false) := by
      simpa only [hreindex, hflip, Bool.false_eq_true, ite_false] using hc
    have hbMin := rational_rectangle_initial_choice_minimal cost hrectangle b sample hb
    have hcMin := rational_rectangle_initial_choice_minimal cost hrectangle c
      (if flipRight then !otherSample else otherSample) hc'
    intro right
    rw [hreindex, hflip]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hsame : c = b
    · rw [hsame]
    · have hopposite : c = !b := by
        cases b <;> cases c
        · exact False.elim (hsame rfl)
        · rfl
        · rfl
        · exact False.elim (hsame rfl)
      rw [hopposite]
      apply le_antisymm
      · simpa only [hopposite, Bool.not_not] using hcMin
          (if flipRight then !right else right)
      · exact hbMin _
  | true =>
    have hc' : cost (!c) (if flipRight then !otherSample else otherSample) ≤
        cost c (if flipRight then !otherSample else otherSample) ∧
        (cost (!c) (if flipRight then !otherSample else otherSample) =
          cost c (if flipRight then !otherSample else otherSample) → c = false) := by
      simpa only [hreindex, hflip, ite_true, Bool.not_not] using hc
    have hvalues := rational_rectangle_initial_values_eq_after_anchor_flip cost hrectangle
      b c sample (if flipRight then !otherSample else otherSample) hb hc'
    intro right
    rw [hreindex, hflip]
    exact (hvalues _).symm

/-- Reversing the bookkeeping orientation of any selected labels preserves
all continuing threshold crossings and a uniformly low terminal row. The
anchor is compared by its selected first-row values; its physical choice
may change under the original-side tie rule. -/
theorem threshold_low_scan_prefix_transport_by_side_reindexing
    {α : Type*} [LinearOrder α]
    (cost otherCost : ℕ → Bool → Bool → Bool → α) (threshold : ℕ → α)
    (choice other flip : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t)
    (hbits : ∀ q, 1 ≤ q → q ≤ t →
      choice q = if flip q then !(other q) else other q)
    (hfirst : ∀ right,
      otherCost 1 (other 0) (other 1) right =
        cost 1 (choice 0) (choice 1) (if flip 2 then !right else right))
    (hlater : ∀ q, 2 ≤ q → q ≤ t → ∀ l own right,
      otherCost q l own right = cost q
        (if flip (q - 1) then !l else l)
        (if flip q then !own else own)
        (if flip (q + 1) then !right else right))
    (hrows : ∀ q, 1 ≤ q → q < t →
      cost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
        threshold q < cost q (choice (q - 1)) (choice q) (!(choice (q + 1))))
    (hterminal : ∀ right,
      cost t (choice (t - 1)) (choice t) right ≤ threshold t) :
    (∀ q, 1 ≤ q → q < t →
      otherCost q (other (q - 1)) (other q) (other (q + 1)) ≤ threshold q ∧
        threshold q < otherCost q (other (q - 1)) (other q) (!(other (q + 1)))) ∧
      (∀ right, otherCost t (other (t - 1)) (other t) right ≤ threshold t) := by
  have hvalue (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) (right : Bool) :
      otherCost q (other (q - 1)) (other q) right =
        cost q (choice (q - 1)) (choice q) (if flip (q + 1) then !right else right) := by
    by_cases hone : q = 1
    · subst q
      exact hfirst right
    · rw [hlater q (by omega) hqt,
        ← hbits (q - 1) (by omega) (by omega), ← hbits q hq hqt]
  constructor
  · intro q hq hqt
    rw [hvalue q hq hqt.le, hvalue q hq hqt.le,
      ← hbits (q + 1) (by omega) (by omega)]
    have hnot : (if flip (q + 1) then !(!(other (q + 1))) else !(other (q + 1))) =
        !(choice (q + 1)) := by
      rw [hbits (q + 1) (by omega) (by omega)]
      cases flip (q + 1) <;> rfl
    rw [hnot]
    exact hrows q hq hqt
  · intro right
    rw [hvalue t ht le_rfl right]
    exact hterminal _

/-- A low finite scan has a concrete transported history after arbitrary
side reindexing. Only the tie-selected anchor may change physically. All
selected labels from one to the terminal label retain their physical sides. -/
theorem exists_reindexed_low_threshold_scan_history
    (cost otherCost : ℕ → Bool → Bool → Bool → ℚ) (threshold : ℕ → ℚ)
    (choice flip : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t)
    (hrectangle : ∀ own, cost 1 false own false + cost 1 true own true =
      cost 1 true own false + cost 1 false own true)
    (hotherRectangle : ∀ own, otherCost 1 false own false + otherCost 1 true own true =
      otherCost 1 true own false + otherCost 1 false own true)
    (hreindex : ∀ q, 1 ≤ q → q ≤ t → ∀ l own right,
      otherCost q l own right = cost q
        (if flip (q - 1) then !l else l)
        (if flip q then !own else own)
        (if flip (q + 1) then !right else right))
    (sample : Bool)
    (hinitial : cost 1 (choice 0) (choice 1) sample ≤
        cost 1 (!(choice 0)) (choice 1) sample ∧
      (cost 1 (choice 0) (choice 1) sample =
        cost 1 (!(choice 0)) (choice 1) sample → choice 0 = false))
    (hrows : ∀ q, 1 ≤ q → q < t →
      cost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
        threshold q < cost q (choice (q - 1)) (choice q) (!(choice (q + 1))))
    (hterminal : ∀ right,
      cost t (choice (t - 1)) (choice t) right ≤ threshold t) :
    ∃ other : ℕ → Bool,
      (∀ q, 1 ≤ q → q ≤ t → other q = if flip q then !(choice q) else choice q) ∧
      (∀ q, t < q → other q = false) ∧
      (∀ right, otherCost 1 (other 0) (other 1) right ≤
          otherCost 1 (!(other 0)) (other 1) right ∧
        (otherCost 1 (other 0) (other 1) right =
          otherCost 1 (!(other 0)) (other 1) right → other 0 = false)) ∧
      (∀ q, 1 ≤ q → q < t →
        otherCost q (other (q - 1)) (other q) (other (q + 1)) ≤ threshold q ∧
          threshold q < otherCost q (other (q - 1)) (other q) (!(other (q + 1)))) ∧
      (∀ right, otherCost t (other (t - 1)) (other t) right ≤ threshold t) := by
  let b := if flip 1 then !(choice 1) else choice 1
  obtain ⟨b₀, hb₀, _⟩ := exists_unique_orientation_of_rational_rectangle
    (fun l right => otherCost 1 l b right) (hotherRectangle b)
  let other := fun q => if q = 0 then b₀ else
    if q ≤ t then (if flip q then !(choice q) else choice q) else false
  have hzero : other 0 = b₀ := by simp only [other, ite_true]
  have hselected (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      other q = if flip q then !(choice q) else choice q := by
    simp only [other, show q ≠ 0 by omega, ite_false, hqt, ite_true]
  have hone : other 1 = b := hselected 1 le_rfl ht
  have hbits (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) :
      choice q = if flip q then !(other q) else other q := by
    rw [hselected q hq hqt]
    cases flip q <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_not]
  have hown : (if flip 1 then !b else b) = choice 1 := by
    cases h : flip 1 <;> simp only [b, h, Bool.false_eq_true, ite_false, ite_true, Bool.not_not]
  have hfirstReindex (l right : Bool) :
      otherCost 1 l b right = cost 1
        (if flip 0 then !l else l) (choice 1) (if flip 2 then !right else right) := by
    rw [hreindex 1 le_rfl ht, hown]
  have hfirstValues := rational_rectangle_initial_values_eq_after_side_reindexing
    (fun l right => cost 1 l (choice 1) right)
    (fun l right => otherCost 1 l b right) (flip 0) (flip 2)
    (choice 0) b₀ sample false (hrectangle (choice 1)) hfirstReindex hinitial (hb₀ false)
  have hfirst (right : Bool) :
      otherCost 1 (other 0) (other 1) right =
        cost 1 (choice 0) (choice 1) (if flip 2 then !right else right) := by
    rw [hzero, hone]
    exact hfirstValues right
  obtain ⟨hrowsOther, hterminalOther⟩ := threshold_low_scan_prefix_transport_by_side_reindexing
    cost otherCost threshold choice other flip t ht hbits hfirst
    (fun q hq hqt => hreindex q (by omega) hqt) hrows hterminal
  refine ⟨other, hselected, ?_, ?_, hrowsOther, hterminalOther⟩
  · intro q hq
    simp only [other, show q ≠ 0 by omega, ite_false, show ¬q ≤ t by omega]
  · intro right
    simpa only [hzero, hone] using hb₀ right

/-- Transport only the continuing prefix. No comparison of the terminal
row is required: births or deletions of a marginal endpoint are checked
separately in the actual family. -/
theorem exists_reindexed_threshold_scan_prefix_history
    (cost otherCost : ℕ → Bool → Bool → Bool → ℚ) (threshold : ℕ → ℚ)
    (choice flip : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t)
    (hrectangle : ∀ own, cost 1 false own false + cost 1 true own true =
      cost 1 true own false + cost 1 false own true)
    (hotherRectangle : ∀ own, otherCost 1 false own false + otherCost 1 true own true =
      otherCost 1 true own false + otherCost 1 false own true)
    (hreindex : ∀ q, 1 ≤ q → q < t → ∀ l own right,
      otherCost q l own right = cost q
        (if flip (q - 1) then !l else l)
        (if flip q then !own else own)
        (if flip (q + 1) then !right else right))
    (sample : Bool)
    (hinitial : cost 1 (choice 0) (choice 1) sample ≤
        cost 1 (!(choice 0)) (choice 1) sample ∧
      (cost 1 (choice 0) (choice 1) sample =
        cost 1 (!(choice 0)) (choice 1) sample → choice 0 = false))
    (hrows : ∀ q, 1 ≤ q → q < t →
      cost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
        threshold q < cost q (choice (q - 1)) (choice q) (!(choice (q + 1)))) :
    ∃ other : ℕ → Bool,
      (∀ q, 1 ≤ q → q ≤ t → other q = if flip q then !(choice q) else choice q) ∧
      (∀ q, t < q → other q = false) ∧
      (∀ right, otherCost 1 (other 0) (other 1) right ≤
          otherCost 1 (!(other 0)) (other 1) right ∧
        (otherCost 1 (other 0) (other 1) right =
          otherCost 1 (!(other 0)) (other 1) right → other 0 = false)) ∧
      (∀ q, 1 ≤ q → q < t →
        otherCost q (other (q - 1)) (other q) (other (q + 1)) ≤ threshold q ∧
          threshold q < otherCost q (other (q - 1)) (other q) (!(other (q + 1)))) := by
  by_cases hone : t = 1
  · subst t
    let b := if flip 1 then !(choice 1) else choice 1
    obtain ⟨b₀, hb₀, _⟩ := exists_unique_orientation_of_rational_rectangle
      (fun l right => otherCost 1 l b right) (hotherRectangle b)
    let other := fun q => if q = 0 then b₀ else if q = 1 then b else false
    have hzero : other 0 = b₀ := by simp only [other, ite_true]
    have hfirst : other 1 = b := by
      simp only [other, show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]
    refine ⟨other, ?_, ?_, ?_, ?_⟩
    · intro q hq hqt
      have hqone : q = 1 := by omega
      subst q
      exact hfirst
    · intro q hq
      simp only [other, show q ≠ 0 by omega, show q ≠ 1 by omega, ite_false]
    · intro right
      rw [hzero, hfirst]
      exact hb₀ right
    · intro q hq hqt
      omega
  have hLong : 1 < t := by omega
  let capped := fun q l own right => if q < t then cost q l own right else threshold q
  let otherCapped := fun q l own right => if q < t then otherCost q l own right else threshold q
  obtain ⟨other, hselected, htail, hotherInitial, hotherRows, _⟩ :=
    exists_reindexed_low_threshold_scan_history capped otherCapped threshold choice flip t
        (by omega)
      (by intro own; simpa only [capped, ite_eq_left hLong] using hrectangle own)
      (by intro own; simpa only [otherCapped, ite_eq_left hLong] using hotherRectangle own)
      (by
        intro q hq _hqt l own right
        by_cases hqt : q < t
        · simpa only [capped, otherCapped, ite_eq_left hqt] using hreindex q hq hqt l own right
        · simp only [capped, otherCapped, ite_eq_right hqt])
      sample (by simpa only [capped, ite_eq_left hLong] using hinitial)
      (by
        intro q hq hqt
        simpa only [capped, ite_eq_left hqt] using hrows q hq hqt)
      (by intro right; simp only [capped, lt_self_iff_false, ite_false, le_refl])
  refine ⟨other, hselected, htail, ?_, ?_⟩
  · intro right
    simpa only [otherCapped, ite_eq_left hLong] using hotherInitial right
  · intro q hq hqt
    simpa only [otherCapped, ite_eq_left hqt] using hotherRows q hq hqt

end BurnsideX.Proof
