/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.CertificationScan
public import Mathlib.Data.Nat.Basic

/-! # Uniqueness of the complete finite certification history -/

@[expose] public section

namespace ART

/-- The two strict crossing inequalities determine the selected Boolean. -/
theorem threshold_toggle_choice_eq {α : Type*} [LinearOrder α]
    (f : Bool → α) (threshold : α) (b c : Bool)
    (hb : f b ≤ threshold ∧ threshold < f (!b))
    (hc : f c ≤ threshold ∧ threshold < f (!c)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact False.elim ((not_lt_of_ge hc.1) hb.2)
  · exact False.elim ((not_lt_of_ge hb.1) hc.2)
  · rfl

/-- Two selected histories satisfying all continuation comparisons and the
terminal test agree in length and in every selected bit. The false tail only
normalizes entries outside the actual finite prefix; no arbitrary extension
is declared unique. -/
theorem threshold_scan_history_unique {α : Type*} [LinearOrder α]
    (cost : ℕ → Bool → Bool → Bool → α) (threshold : ℕ → α)
    (choice other : ℕ → Bool) (t u : ℕ)
    (ht : 1 ≤ t) (hu : 1 ≤ u)
    (hzero : choice 0 = other 0) (hone : choice 1 = other 1)
    (hchoice : ∀ q, 1 ≤ q → q < t →
      cost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
      threshold q < cost q (choice (q - 1)) (choice q) (!(choice (q + 1))))
    (hother : ∀ q, 1 ≤ q → q < u →
      cost q (other (q - 1)) (other q) (other (q + 1)) ≤ threshold q ∧
      threshold q < cost q (other (q - 1)) (other q) (!(other (q + 1))))
    (hterminalChoice :
      (cost t (choice (t - 1)) (choice t) false ≤ threshold t ↔
        cost t (choice (t - 1)) (choice t) true ≤ threshold t))
    (hterminalOther :
      (cost u (other (u - 1)) (other u) false ≤ threshold u ↔
        cost u (other (u - 1)) (other u) true ≤ threshold u))
    (htailChoice : ∀ q, t < q → choice q = false)
    (htailOther : ∀ q, u < q → other q = false) :
    t = u ∧ choice = other := by
  have hprefix : ∀ q, q ≤ min t u → choice q = other q := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      by_cases hqzero : q = 0
      · simpa only [hqzero] using hzero
      by_cases hqone : q = 1
      · simpa only [hqone] using hone
      have hq₂ : 2 ≤ q := by omega
      have hqT := (min_le_left t u)
      have hqU := (min_le_right t u)
      have hprev : choice (q - 1 - 1) = other (q - 1 - 1) :=
        ih (q - 1 - 1) (by omega) (by omega)
      have hown : choice (q - 1) = other (q - 1) :=
        ih (q - 1) (by omega) (by omega)
      have hc := hchoice (q - 1) (by omega) (by omega)
      have ho := hother (q - 1) (by omega) (by omega)
      have hnext : q - 1 + 1 = q := by omega
      rw [hnext] at hc ho
      rw [← hprev, ← hown] at ho
      exact threshold_toggle_choice_eq
        (cost (q - 1) (choice (q - 1 - 1)) (choice (q - 1)))
        (threshold (q - 1)) (choice q) (other q) hc ho
  have hnotEarlier : ¬t < u := by
    intro hlt
    have hprev := hprefix (t - 1) (by omega)
    have hown := hprefix t (by omega)
    have hcross := hother t ht hlt
    rw [hprev, hown] at hterminalChoice
    cases hb : other (t + 1) with
    | false =>
      have hlo : cost t (other (t - 1)) (other t) false ≤ threshold t := by
        simpa only [hb] using hcross.1
      have hhi : threshold t < cost t (other (t - 1)) (other t) true := by
        simpa only [hb, Bool.not_false] using hcross.2
      exact (not_lt_of_ge (hterminalChoice.mp hlo)) hhi
    | true =>
      have hlo : cost t (other (t - 1)) (other t) true ≤ threshold t := by
        simpa only [hb] using hcross.1
      have hhi : threshold t < cost t (other (t - 1)) (other t) false := by
        simpa only [hb, Bool.not_true] using hcross.2
      exact (not_lt_of_ge (hterminalChoice.mpr hlo)) hhi
  have hnotLater : ¬u < t := by
    intro hlt
    have hprev := hprefix (u - 1) (by omega)
    have hown := hprefix u (by omega)
    have hcross := hchoice u hu hlt
    rw [← hprev, ← hown] at hterminalOther
    cases hb : choice (u + 1) with
    | false =>
      have hlo : cost u (choice (u - 1)) (choice u) false ≤ threshold u := by
        simpa only [hb] using hcross.1
      have hhi : threshold u < cost u (choice (u - 1)) (choice u) true := by
        simpa only [hb, Bool.not_false] using hcross.2
      exact (not_lt_of_ge (hterminalOther.mp hlo)) hhi
    | true =>
      have hlo : cost u (choice (u - 1)) (choice u) true ≤ threshold u := by
        simpa only [hb] using hcross.1
      have hhi : threshold u < cost u (choice (u - 1)) (choice u) false := by
        simpa only [hb, Bool.not_true] using hcross.2
      exact (not_lt_of_ge (hterminalOther.mpr hlo)) hhi
  have htu : t = u := by omega
  refine ⟨htu, funext fun q => ?_⟩
  by_cases hq : q ≤ t
  · exact hprefix q (by omega)
  · exact (htailChoice q (by omega)).trans (htailOther q (by omega)).symm

end ART
