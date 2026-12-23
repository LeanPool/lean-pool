/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Newton.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # CenterAcceleration -/

@[expose] public section

noncomputable section

namespace LeanNewton

open BigOperators

/-!
# Exact center-of-charge acceleration bridge

This file turns the already-proved finite current balance into a second
centered difference identity.  It is an algebraic readout theorem: it does
not introduce a force, a trajectory, or a gravitational interpretation.
The only physical admissibility requirement for the center is a nonzero,
common excess-charge denominator.
-/

variable {Site : Type} [Fintype Site]

/-- The first moment divided by the common charge denominator. -/
def centerOfCharge (coordinate charge : Site → ℝ) (total : ℝ) : ℝ :=
  firstMoment coordinate charge / total

/-- The centered second difference of the charge center divided by the squared time step. -/
def centeredCenterAcceleration (dt : ℝ)
    (coordinate chargePrev chargeCurrent chargeNext : Site → ℝ)
    (total : ℝ) : ℝ :=
  (centerOfCharge coordinate chargeNext total
      - 2 * centerOfCharge coordinate chargeCurrent total
      + centerOfCharge coordinate chargePrev total) / dt ^ 2

/-- The change in the bond-current moment normalized by charge and squared time step. -/
def centeredCurrentMomentVariation (dt : ℝ)
    (coordinate : Site → ℝ)
    (currentPrev currentNext : Site → Site → ℝ) (total : ℝ) : ℝ :=
  (bondCurrentMoment coordinate currentNext
      - bondCurrentMoment coordinate currentPrev) / (2 * total * dt ^ 2)

theorem center_of_charge_acceleration_eq_current_variation
    (dt total : ℝ) (coordinate : Site → ℝ)
    (chargePrev chargeCurrent chargeNext : Site → ℝ)
    (currentPrev currentNext : Site → Site → ℝ)
    (hdt : dt ≠ 0) (htotal : total ≠ 0)
    (hbalancePrev : localCurrentBalance chargePrev chargeCurrent currentPrev)
    (hbalanceNext : localCurrentBalance chargeCurrent chargeNext currentNext)
    (hantiPrev : ∀ i j, currentPrev i j = -currentPrev j i)
    (hantiNext : ∀ i j, currentNext i j = -currentNext j i) :
    centeredCenterAcceleration dt coordinate chargePrev chargeCurrent chargeNext total =
      centeredCurrentMomentVariation dt coordinate currentPrev currentNext total := by
  have hprev := first_moment_increment coordinate chargePrev chargeCurrent
    currentPrev hbalancePrev hantiPrev
  have hnext := first_moment_increment coordinate chargeCurrent chargeNext
    currentNext hbalanceNext hantiNext
  have hsecond :
      firstMoment coordinate chargeNext
        - 2 * firstMoment coordinate chargeCurrent
        + firstMoment coordinate chargePrev =
        (bondCurrentMoment coordinate currentNext
          - bondCurrentMoment coordinate currentPrev) / 2 := by
    linarith
  unfold centeredCenterAcceleration centeredCurrentMomentVariation
    centerOfCharge
  calc
    (firstMoment coordinate chargeNext / total
        - 2 * (firstMoment coordinate chargeCurrent / total)
        + firstMoment coordinate chargePrev / total) / dt ^ 2 =
        (firstMoment coordinate chargeNext
          - 2 * firstMoment coordinate chargeCurrent
          + firstMoment coordinate chargePrev) /
          (total * dt ^ 2) := by
            field_simp [hdt, htotal]
    _ = ((bondCurrentMoment coordinate currentNext
          - bondCurrentMoment coordinate currentPrev) / 2) /
          (total * dt ^ 2) := by rw [hsecond]
    _ = (bondCurrentMoment coordinate currentNext
          - bondCurrentMoment coordinate currentPrev) /
          (2 * total * dt ^ 2) := by
            ring

theorem center_of_charge_acceleration_eq_current_variation_of_conserved_charge
    (dt total : ℝ) (coordinate : Site → ℝ)
    (chargePrev chargeCurrent chargeNext : Site → ℝ)
    (currentPrev currentNext : Site → Site → ℝ)
    (hdt : dt ≠ 0) (htotal : total ≠ 0)
    (hbalancePrev : localCurrentBalance chargePrev chargeCurrent currentPrev)
    (hbalanceNext : localCurrentBalance chargeCurrent chargeNext currentNext)
    (hantiPrev : ∀ i j, currentPrev i j = -currentPrev j i)
    (hantiNext : ∀ i j, currentNext i j = -currentNext j i) :
    (∑ i, chargeCurrent i = ∑ i, chargePrev i) ∧
    (∑ i, chargeNext i = ∑ i, chargeCurrent i) ∧
    centeredCenterAcceleration dt coordinate chargePrev chargeCurrent chargeNext total =
      centeredCurrentMomentVariation dt coordinate currentPrev currentNext total := by
  refine ⟨total_charge_conserved chargePrev chargeCurrent currentPrev
      hbalancePrev hantiPrev,
    total_charge_conserved chargeCurrent chargeNext currentNext
      hbalanceNext hantiNext, ?_⟩
  exact center_of_charge_acceleration_eq_current_variation dt total coordinate
    chargePrev chargeCurrent chargeNext currentPrev currentNext hdt htotal
    hbalancePrev hbalanceNext hantiPrev hantiNext

end LeanNewton
end
