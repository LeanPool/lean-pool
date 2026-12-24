/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailCost
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! # Splitting the series at support 140

At orders from 220 through 528 use a polynomial through degree 70,
where the positive-degree terms have 95 percent of the budget. The
remaining five percent pays for the tail of the support sum.
-/

public section

namespace LiebAll.Cycles.Bands

open Lieb Real Finset

variable {m n k : ℕ}

/-- Checks the short coefficients and partial support costs against the band allowance. -/
@[expose] def frontCheck (d : Band) (t : Targets) (i : ℕ) : Bool :=
  decide (20 * (t.head (i+1) + partialCost t d.top (i+1) 140) ≤
    19 * d.coeffs[i]?.getD 0)

/-- Checks the coefficient count, bounding lines and tail bound for a medium-order band. -/
@[expose] def mediumCheck (d : Band) (t : Targets) : Bool :=
  decide (d.coeffs.length = 70) && verify units d.coeffs d.top d.start d.blocks &&
    tailCheck t d.top

/-- The part of the coefficient sum from support sizes at most 140. -/
@[expose] noncomputable def front (p : Nat.Partition n) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Icc 2 n with l ≤ 140, if hl : l ≤ n then charCoeff p hl k (15/4) R else 0

theorem front_zero (p : Nat.Partition n) (R : ℝ) (hk : 70 < k) :
    front p R k = 0 := by
  apply sum_eq_zero
  intro l hl
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  rw [dite_eq_left (mem_Icc.mp h).2, charCoeff, mass_impossible _ (by omega), mul_zero]

theorem front_le (d : Band) (t : Targets) (p : Nat.Partition n)
    (hd : 2 ≤ d.top) {R : ℝ} {i : ℕ}
    (hR : 0 ≤ R) (hcap : R ≤ matchCap d.top (i + 1))
    (he : ∀ l, 21 ≤ l → ∀ hl : l ≤ n, Tableau.supportMass p hl ≤ t.cap l)
    (hs : units * shortCoeff p R (i+1) ≤ t.head (i+1))
    (h : frontCheck d t i = true) :
    front p R (i+1) ≤ 19/20 * ((d.coeffs[i]?.getD 0 : ℕ) / (units : ℝ)) := by
  have h₀ : units * front p R (i+1) ≤
      (t.head (i+1) + (partialCost t d.top (i+1) 140 : ℝ)) := by
    rw [front, ← sum_filter_add_sum_filter_not _ (fun l : ℕ => l ≤ 20), mul_add]
    apply add_le_add
    · rw [filter_filter]
      simp_rw [show ∀ l : ℕ, (l ≤ 140 ∧ l ≤ 20) ↔ l ≤ 20 by intro l; omega]
      exact hs
    rw [mul_sum, partialCost_eq, Nat.cast_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (s := ((Icc 2 n).filter (fun l => l ≤ 140)).filter (fun l => ¬l ≤ 20))
      (t := range 141) (fun l hl => mem_range.mpr
        (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hl).1).2))
      (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro l hl
    have hl₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
    have hl₂ : 21 ≤ l := lt_of_not_ge (mem_filter.mp hl).2
    rw [dite_eq_left hl₁]
    exact term_sound t p hl₁ hl₂ hd hR hcap (he l hl₂ hl₁)
  have h₁ : 20 * ((t.head (i+1):ℝ) + partialCost t d.top (i+1) 140) ≤
      19 * (d.coeffs[i]?.getD 0 : ℕ) := by exact_mod_cast of_decide_eq_true h
  have h₂ : (0:ℝ) < units := Nat.cast_pos.mpr units_pos
  field_simp
  linarith only [h₀,h₁]

theorem seriesCoeff_le_front (t : Targets) (p : Nat.Partition n)
    (hm : 220 ≤ m) (hn : n ≤ m)
    {R : ℕ → ℝ} (hR : 0 ≤ R k) (hcap : R k ≤ matchCap m k)
    (he : ∀ l, 21 ≤ l → ∀ hl : l ≤ n, Tableau.supportMass p hl ≤ t.cap l)
    (h : tailCheck t m = true) :
    seriesCoeff p (15/4) R k ≤ front p (R k) k +
      5/101 * exp (-(13*m/250)) * (7/50:ℝ)^k := by
  rw [seriesCoeff, ← sum_filter_add_sum_filter_not _ (fun l : ℕ => l ≤ 140)]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (tailCheck_sound h) (by positivity))
  rw [tailCost_eq, Nat.sub_add_cancel (by omega), Nat.cast_sum, sum_div, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (s := (Icc 2 n).filter (fun l => ¬l ≤ 140)) (t := Icc 141 m)
    (fun l hl => mem_Icc.mpr ⟨lt_of_not_ge (mem_filter.mp hl).2,
      (mem_Icc.mp (mem_filter.mp hl).1).2.trans hn⟩) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro l hl
  have hl₁ := (mem_Icc.mp (mem_filter.mp hl).1).2
  have hl₂ : 141 ≤ l := lt_of_not_ge (mem_filter.mp hl).2
  rw [dite_eq_left hl₁]
  exact tailTerm_sound t p hl₁ (by omega) hR hcap (he l (by omega) hl₁)

end LiebAll.Cycles.Bands
