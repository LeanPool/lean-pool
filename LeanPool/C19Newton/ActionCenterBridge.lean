/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.LatticeDiracDerivation.Gauge.Noether
public import LeanPool.C19Newton.CenterAcceleration

/-! # ActionCenterBridge -/

@[expose] public section

noncomputable section

namespace LeanNewton

open BigOperators
open LeanDirac

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- The phase-charge readout supplied by the complete v40.5 centered update. -/
def actionPhaseCharge (dt : ℝ) (left right : State Site) : Site → ℝ :=
  LeanGauge.Matter.charge dt left right

/-- The first spatial moment of the action-derived outward bond flux. -/
def actionOutwardMoment (coordinate : Site → ℝ)
    (state : State Site) (bond : Edge → Bond Site) : ℝ :=
  ∑ site, coordinate site * LeanGauge.Matter.outward state bond site

theorem action_phase_charge_first_moment_increment
    (dt : ℝ) (hdt : dt ≠ 0)
    (coordinate : Site → ℝ)
    (previous current next : State Site)
    (bond : Edge → Bond Site)
    (step : next = LeanGauge.advance dt bond previous current) :
    firstMoment coordinate (actionPhaseCharge dt current next) -
        firstMoment coordinate (actionPhaseCharge dt previous current) =
      -dt * actionOutwardMoment coordinate current bond := by
  have hlocal (site : Site) :=
    LeanGauge.Matter.continuity dt hdt previous current next bond step site
  unfold firstMoment actionPhaseCharge actionOutwardMoment
  have hcharge (site : Site) :
      LeanGauge.Matter.charge dt current next site -
          LeanGauge.Matter.charge dt previous current site =
        -dt * LeanGauge.Matter.outward current bond site := by
    have hl := hlocal site
    field_simp [hdt] at hl
    linarith
  calc
    (∑ i, coordinate i * LeanGauge.Matter.charge dt current next i) -
        ∑ i, coordinate i * LeanGauge.Matter.charge dt previous current i =
      ∑ i, (coordinate i * LeanGauge.Matter.charge dt current next i -
        coordinate i * LeanGauge.Matter.charge dt previous current i) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, coordinate i *
        (LeanGauge.Matter.charge dt current next i -
          LeanGauge.Matter.charge dt previous current i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = ∑ i, coordinate i *
        (-dt * LeanGauge.Matter.outward current bond i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcharge]
    _ = -dt * ∑ i, coordinate i *
        LeanGauge.Matter.outward current bond i := by
          calc
            (∑ i, coordinate i *
                (-dt * LeanGauge.Matter.outward current bond i)) =
                ∑ i, (-dt) * (coordinate i *
                  LeanGauge.Matter.outward current bond i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
            _ = -dt * ∑ i, coordinate i *
                LeanGauge.Matter.outward current bond i := by
                  rw [Finset.mul_sum]

theorem action_centered_center_acceleration_eq_outward_moment_variation
    (dt total : ℝ) (hdt : dt ≠ 0) (htotal : total ≠ 0)
    (coordinate : Site → ℝ)
    (previous current next following : State Site)
    (bond : Edge → Bond Site)
    (stepCurrent : next = LeanGauge.advance dt bond previous current)
    (stepFollowing : following = LeanGauge.advance dt bond current next) :
    centeredCenterAcceleration dt coordinate
        (actionPhaseCharge dt previous current)
        (actionPhaseCharge dt current next)
        (actionPhaseCharge dt next following) total =
      -(actionOutwardMoment coordinate next bond -
          actionOutwardMoment coordinate current bond) / (total * dt) := by
  have hprev := action_phase_charge_first_moment_increment dt hdt coordinate
    previous current next bond stepCurrent
  have hnext := action_phase_charge_first_moment_increment dt hdt coordinate
    current next following bond stepFollowing
  unfold centeredCenterAcceleration centerOfCharge
  have hsecond :
      firstMoment coordinate (actionPhaseCharge dt next following) -
          2 * firstMoment coordinate (actionPhaseCharge dt current next) +
          firstMoment coordinate (actionPhaseCharge dt previous current) =
        -dt * (actionOutwardMoment coordinate next bond -
          actionOutwardMoment coordinate current bond) := by
    linarith
  field_simp [hdt, htotal]
  rw [hsecond]
  ring

end LeanNewton

end
