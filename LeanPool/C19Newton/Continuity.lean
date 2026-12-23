/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity -/

@[expose] public section

noncomputable section

namespace LeanNewton

open BigOperators

/-!
# Finite current-to-moment bridge

These lemmas separate transport algebra from the physical sign question.  A
local balance equation is supplied as an explicit hypothesis; the theorems
then derive total-charge conservation and the exact first-moment increment.
No force, trajectory, or Newtonian interpretation is assumed.
-/

variable {Site : Type} [Fintype Site]

/-- The total directed current leaving a site. -/
def currentDivergence (current : Site → Site → ℝ) (i : Site) : ℝ :=
  ∑ j, current i j

/-- The local continuity condition for two consecutive charge readings. -/
def localCurrentBalance (chargePrev chargeNext : Site → ℝ)
    (current : Site → Site → ℝ) : Prop :=
  ∀ i, chargeNext i - chargePrev i = -currentDivergence current i

/-- The coordinate-weighted total charge. -/
def firstMoment (coordinate charge : Site → ℝ) : ℝ :=
  ∑ i, coordinate i * charge i

/-- The first moment of the directed current over all ordered site pairs. -/
def bondCurrentMoment (coordinate : Site → ℝ)
    (current : Site → Site → ℝ) : ℝ :=
  ∑ i, ∑ j, (coordinate j - coordinate i) * current i j

theorem current_double_sum_zero
    (current : Site → Site → ℝ)
    (hanti : ∀ i j, current i j = -current j i) :
    (∑ i, ∑ j, current i j) = 0 := by
  have hswap :
      (∑ i, ∑ j, current j i) = ∑ i, ∑ j, current i j := by
    rw [Finset.sum_comm]
  have hneg : (∑ i, ∑ j, current i j) =
      -(∑ i, ∑ j, current i j) := by
    calc
      (∑ i, ∑ j, current i j) = ∑ i, ∑ j, -current j i := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hanti i j
      _ = -(∑ i, ∑ j, current j i) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(∑ i, ∑ j, current i j) := by rw [hswap]
  linarith

theorem total_charge_conserved
    (chargePrev chargeNext : Site → ℝ)
    (current : Site → Site → ℝ)
    (hbalance : localCurrentBalance chargePrev chargeNext current)
    (hanti : ∀ i j, current i j = -current j i) :
    (∑ i, chargeNext i) = ∑ i, chargePrev i := by
  unfold localCurrentBalance currentDivergence at hbalance
  have hpoint : ∀ i, chargeNext i = chargePrev i - ∑ j, current i j := by
    intro i
    linarith [hbalance i]
  calc
    (∑ i, chargeNext i) = ∑ i, (chargePrev i - ∑ j, current i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ = (∑ i, chargePrev i) - ∑ i, ∑ j, current i j := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i, chargePrev i := by
      rw [current_double_sum_zero current hanti]
      ring

theorem first_moment_increment
    (coordinate chargePrev chargeNext : Site → ℝ)
    (current : Site → Site → ℝ)
    (hbalance : localCurrentBalance chargePrev chargeNext current)
    (hanti : ∀ i j, current i j = -current j i) :
    firstMoment coordinate chargeNext - firstMoment coordinate chargePrev =
      bondCurrentMoment coordinate current / 2 := by
  unfold firstMoment bondCurrentMoment localCurrentBalance currentDivergence at *
  have hlocal :
      (∑ i, coordinate i * chargeNext i) -
          ∑ i, coordinate i * chargePrev i =
        -(∑ i, ∑ j, coordinate i * current i j) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, (coordinate i * chargeNext i -
        coordinate i * chargePrev i)) =
          ∑ i, coordinate i * (chargeNext i - chargePrev i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = ∑ i, coordinate i * (-∑ j, current i j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hbalance i]
      _ = -(∑ i, ∑ j, coordinate i * current i j) := by
            simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hswap :
      (∑ i, ∑ j, coordinate j * current i j) =
        -(∑ i, ∑ j, coordinate i * current i j) := by
    calc
      (∑ i, ∑ j, coordinate j * current i j) =
          ∑ i, ∑ j, coordinate i * current j i := by
            rw [Finset.sum_comm]
      _ = -(∑ i, ∑ j, coordinate i * current i j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hanti]
        ring
  rw [hlocal]
  rw [show (∑ i, ∑ j, (coordinate j - coordinate i) * current i j) =
      (∑ i, ∑ j, coordinate j * current i j) -
        (∑ i, ∑ j, coordinate i * current i j) by
      simp_rw [sub_mul]
      calc
        (∑ i, ∑ j, (coordinate j * current i j -
          coordinate i * current i j)) =
            ∑ i, ((∑ j, coordinate j * current i j) -
              (∑ j, coordinate i * current i j)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_sub_distrib]
        _ = (∑ i, ∑ j, coordinate j * current i j) -
              (∑ i, ∑ j, coordinate i * current i j) := by
                rw [Finset.sum_sub_distrib]]
  rw [hswap]
  ring

theorem first_moment_increment_zero_of_zero_current
    (coordinate chargePrev chargeNext : Site → ℝ)
    (current : Site → Site → ℝ)
    (hbalance : localCurrentBalance chargePrev chargeNext current)
    (hzero : ∀ i j, current i j = 0) :
    firstMoment coordinate chargeNext =
      firstMoment coordinate chargePrev := by
  have hanti : ∀ i j, current i j = -current j i := by
    intro i j
    simp [hzero]
  have h := first_moment_increment coordinate chargePrev chargeNext current
    hbalance hanti
  rw [show bondCurrentMoment coordinate current = 0 by simp [bondCurrentMoment, hzero]] at h
  linarith

theorem first_moment_decreases_iff_negative_current_moment
    (coordinate chargePrev chargeNext : Site → ℝ)
    (current : Site → Site → ℝ)
    (hbalance : localCurrentBalance chargePrev chargeNext current)
    (hanti : ∀ i j, current i j = -current j i) :
    firstMoment coordinate chargeNext < firstMoment coordinate chargePrev ↔
      bondCurrentMoment coordinate current < 0 := by
  rw [show firstMoment coordinate chargeNext < firstMoment coordinate chargePrev ↔
      firstMoment coordinate chargeNext - firstMoment coordinate chargePrev < 0 by
        constructor <;> intro h <;> linarith]
  rw [first_moment_increment coordinate chargePrev chargeNext current hbalance hanti]
  constructor <;> intro h <;> linarith

end LeanNewton
end
