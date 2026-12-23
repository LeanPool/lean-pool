/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Newton.ActionCenterBridge
meta import LeanPoolLinters.Challenge

/-! # Native phase charge and center acceleration -/

challenge_pair

open LeanDirac LeanNewton

public theorem problem_action_phase_charge_first_moment_increment :
    ∀ {Site Edge : Type} [Fintype Site] [Fintype Edge] (dt : ℝ) (_hdt : dt ≠ 0)
    (coordinate : Site → ℝ)
    (previous current next : State Site)
    (bond : Edge → Bond Site)
    (_step : next = LeanGauge.advance dt bond previous current),
    firstMoment coordinate (actionPhaseCharge dt current next) -
        firstMoment coordinate (actionPhaseCharge dt previous current) =
      -dt * actionOutwardMoment coordinate current bond :=
  _root_.LeanNewton.action_phase_charge_first_moment_increment

public theorem problem_action_centered_center_acceleration_eq_outward_moment_variation :
    ∀ {Site Edge : Type} [Fintype Site] [Fintype Edge] (dt total : ℝ)
    (_hdt : dt ≠ 0) (_htotal : total ≠ 0)
    (coordinate : Site → ℝ)
    (previous current next following : State Site)
    (bond : Edge → Bond Site)
    (_stepCurrent : next = LeanGauge.advance dt bond previous current)
    (_stepFollowing : following = LeanGauge.advance dt bond current next),
    centeredCenterAcceleration dt coordinate
        (actionPhaseCharge dt previous current)
        (actionPhaseCharge dt current next)
        (actionPhaseCharge dt next following) total =
      -(actionOutwardMoment coordinate next bond -
          actionOutwardMoment coordinate current bond) / (total * dt) :=
  _root_.LeanNewton.action_centered_center_acceleration_eq_outward_moment_variation
