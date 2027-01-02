/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Newton.ActionCenterBridge
public import LeanPool.C19Newton.IndependentNewtonianTarget
public import LeanPool.C19Newton.PacketResponse
public import LeanPool.C19Newton.Release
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

open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open scoped LeanEinstein.Stage2

public theorem problem_radial_limit :
    ∀ {r : ℝ} (_hr : 0 < r),
    Tendsto (fun b : ℝ => -(coupling * sourceMass) / (r * (r + b)))
      (𝓝[>] 0) (𝓝 (-(coupling * sourceMass) / r^2)) ∧
      -(coupling * sourceMass) / r^2 < 0 :=
  _root_.LeanNewton.radial_limit

public theorem problem_measured_slope :
    ∀ (n : ℕ) (i : Site) (_hi : i ≠ 0),
    HasDerivAt (fun s => (observed n i s).re)
      (sensitivity * deriv (fun s => relativeDent s n i) 0) 0 :=
  _root_.LeanNewton.measured_slope

public theorem problem_far_release :
    ∀ (a : ℝ) (_ha : a ≠ 1),
    ∀ᶠ i : Site in cofinite, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Stage1.FreelyEvolves (1/19) (history s) ∧
      Complex.normSq (root i s) = 1 ∧ Complex.normSq (root i (a*s)) = 1 ∧
      admixture i 1 s = 0 ∧ admixture i a s ≠ 0 :=
  _root_.LeanNewton.far_release

public theorem problem_two_site_clock_sector_does_not_determine_action_moment :
    (fun site => LeanDirac.density (twoSiteAlignedState.chi site)) =
        (fun site => LeanDirac.density (twoSiteState.chi site)) ∧
      directedCurrentMoment twoSiteGeometry twoSiteAlignedState twoSiteCoordinate = 0 ∧
      directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate < 0 :=
  _root_.LeanNewton.two_site_clock_sector_does_not_determine_action_moment

public theorem problem_two_site_phase_family_not_closed_one_step :
    ∀ z : ℂ,
      LeanGauge.advance 1 (c19Bond twoSiteGeometry) twoSiteState twoSiteState ≠
        twoSitePhaseState z :=
  _root_.LeanNewton.two_site_phase_family_not_closed_one_step

public theorem problem_two_site_action_update_inward_current_witness :
    ∀ (h : ℝ),
    directedCurrentMoment twoSiteGeometry
        (LeanGauge.advance h (c19Bond twoSiteGeometry)
          (twoSiteTurningPrevious h) twoSiteState)
        twoSiteCoordinate < 0 ∧
      LeanGauge.advance h (c19Bond twoSiteGeometry)
          (twoSiteTurningPrevious h) twoSiteState = twoSiteState ∧
      (LeanGauge.acceleration twoSiteState
        (c19Bond twoSiteGeometry)).psi false 1 ≠ 0 :=
  _root_.LeanNewton.two_site_action_update_inward_current_witness

public theorem problem_center_acceleration_inverse_square_of_clock_response :
    ∀ (K r : ℝ) (_hK : 0 < K) (_hr : 0 < r)
    (measuredAcceleration : ℝ → ℝ)
    (_hresponse : ∀ b : ℝ,
      measuredAcceleration b = responseAccelerationAt K r b),
    Tendsto measuredAcceleration (𝓝[>] 0)
      (𝓝 (-K * (coupling * sourceMass) / r ^ 2)) ∧
    ∀ b : ℝ, 0 < b → measuredAcceleration b < 0 :=
  _root_.LeanNewton.center_acceleration_inverse_square_of_clock_response

public theorem problem_native_point_readout_to_independent_kernel :
    ∀ (n : ℕ) (a : ℕ → ℝ) (offset : ℕ → Site)
    (_positive : ∀ j, 0 < a j) (_mesh : Tendsto a atTop (𝓝 0))
    (x : NewtonSpace) (_hx : x ≠ 0)
    (_sep : Tendsto (fun j => a j * latticeRadius (offset j)) atTop (𝓝 ‖x‖)),
    Tendsto (fun j => reading n (a j) (offset j)) atTop (𝓝 (independentClockTarget x)) :=
  _root_.LeanNewton.native_point_readout_to_independent_kernel

public theorem problem_native_clock_contrast_to_independent_kernel :
    ∀ (n : ℕ) (a : ℕ → ℝ) (inner outer : ℕ → Site)
    (_positive : ∀ j, 0 < a j) (_mesh : Tendsto a atTop (𝓝 0))
    {r b : ℝ} (_hr : 0 < r) (_hb : 0 < b)
    (_hin : Tendsto (fun j => a j * latticeRadius (inner j)) atTop (𝓝 r))
    (_hout : Tendsto (fun j => a j * latticeRadius (outer j)) atTop (𝓝 (r + b))),
    Tendsto (fun j => (reading n (a j) (outer j) - reading n (a j) (inner j)) / b)
      atTop (𝓝 ((independentClockTarget (independentAxis (r + b)) -
        independentClockTarget (independentAxis r)) / b)) :=
  _root_.LeanNewton.native_clock_contrast_to_independent_kernel

public theorem problem_independent_clock_short_baseline_limit :
    ∀ {r : ℝ} (_hr : 0 < r),
    Tendsto (fun b : ℝ => (independentClockTarget (independentAxis (r + b)) -
      independentClockTarget (independentAxis r)) / b) (𝓝[>] 0)
      (𝓝 (-(coupling * sourceMass) / r ^ 2)) ∧
      -(coupling * sourceMass) / r ^ 2 < 0 :=
  _root_.LeanNewton.independent_clock_short_baseline_limit

public theorem problem_unit_axis_native_independent_witness :
    ∀ (n : ℕ),
    0 < independentClockTarget (independentAxis 1) ∧
    Tendsto (fun j => reading n (unitAxisSpacing j) (unitAxisOffset j))
      atTop (𝓝 (independentClockTarget (independentAxis 1))) :=
  _root_.LeanNewton.unit_axis_native_independent_witness
