/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Attainment
public import LeanPool.EquivalencePrincipleInterface.Basic
public import LeanPool.EquivalencePrincipleInterface.Evolution
public import LeanPool.EquivalencePrincipleInterface.Falsification
public import LeanPool.EquivalencePrincipleInterface.Observations
public import LeanPool.EquivalencePrincipleInterface.Regimes
meta import LeanPoolLinters.Challenge

/-! # EquivalencePrincipleInterface exercises

Each exercise gives the complete statement of a registered result.
-/

open LeanPool.EquivalencePrincipleInterface

challenge_pair

public theorem eotvos_null_condition_challenge :
    ∀ {g sigma H c1 c2 : Rat} (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hden : 0 < 2 + hesitance sigma H * (c1 + c2)),
    (eotvos g (hesitance sigma H) c1 c2 = 0
      ↔ sigma = 0 ∨ c1 = c2)
    ∧ (0 < eotvos g (hesitance sigma H) c1 c2
      ↔ 0 < sigma ∧ c2 < c1)
    ∧ (eotvos g (hesitance sigma H) c1 c2 < 0
      ↔ 0 < sigma ∧ c1 < c2)
    ∧ diffAccel g (hesitance sigma H) c1 c2
      = g * hesitance sigma H * (c1 - c2) :=
  LeanPool.EquivalencePrincipleInterface.eotvos_null_condition

public theorem hesitance_width_identification_challenge :
    ∀ {sigma H : Rat} (_hH : 0 < H) (_hs : 0 ≤ sigma),
    0 ≤ hesitance sigma H
    ∧ hesitance sigma H < 1
    ∧ sigma = H * hesitance sigma H
        / (1 - hesitance sigma H)
    ∧ (∀ s2 : Rat, sigma < s2
        → hesitance sigma H < hesitance s2 H)
    ∧ (∀ t : Rat, t ≠ 0
        → hesitance (t * sigma) (t * H)
          = hesitance sigma H)
    ∧ (hesitance sigma H = 0 ↔ sigma = 0) :=
  LeanPool.EquivalencePrincipleInterface.hesitance_width_identification

public theorem eotvos_exact_formula_inversion_challenge :
    ∀ {g h c1 c2 : Rat} (_hg : g ≠ 0) (_hh : h ≠ 0)
    (_hden2 : 2 + h * (c1 + c2) ≠ 0)
    (_hc : c2 < c1)
    (_hden : 2 * (c1 - c2)
      - eotvos g h c1 c2 * (c1 + c2) ≠ 0),
    eotvos g h c1 c2
      = 2 * h * (c1 - c2) / (2 + h * (c1 + c2))
    ∧ h = 2 * eotvos g h c1 c2
        / (2 * (c1 - c2)
          - eotvos g h c1 c2 * (c1 + c2))
    ∧ c1 - c2 = eotvos g h c1 c2
        * (2 + h * (c1 + c2)) / (2 * h)
    ∧ (∀ t : Rat, t ≠ 0
        → eotvos (t * g) h c1 c2 = eotvos g h c1 c2)
    ∧ (∀ h2 : Rat, h < h2
        → 0 < 2 + h * (c1 + c2)
        → 0 < 2 + h2 * (c1 + c2)
        → eotvos g h c1 c2 < eotvos g h2 c1 c2) :=
  LeanPool.EquivalencePrincipleInterface.eotvos_exact_formula_inversion

public theorem three_body_closure_ratios_challenge :
    ∀ {g h c1 c2 c3 : Rat} (_hg : g ≠ 0) (_hh : h ≠ 0)
    (_hc : c1 ≠ c3),
    diffAccel g h c1 c2 + diffAccel g h c2 c3
      = diffAccel g h c1 c3
    ∧ diffAccel g h c1 c2 / diffAccel g h c1 c3
      = (c1 - c2) / (c1 - c3)
    ∧ diffAccel g h c1 c2 * (c1 - c3)
      = diffAccel g h c1 c3 * (c1 - c2)
    ∧ (∀ t : Rat,
        diffAccel g h (c1 + t) (c2 + t)
          = diffAccel g h c1 c2) :=
  LeanPool.EquivalencePrincipleInterface.three_body_closure_ratios

public theorem pair_step_curvature_challenge :
    ∀ {tau delta d0 u0 : Rat} (_htau : tau ≠ 0)
    (n : Nat),
    velAt tau delta d0 u0 (n + 1)
      - velAt tau delta d0 u0 n = tau * delta
    ∧ sepAt tau delta d0 u0 (n + 1)
      - sepAt tau delta d0 u0 n
      = tau * velAt tau delta d0 u0 (n + 1)
    ∧ displacementCurvature tau delta d0 u0 n
      = tau * tau * delta
    ∧ (0 < displacementCurvature tau delta d0 u0 n
      ↔ 0 < delta)
    ∧ pairStepInv tau delta
        (pairStep tau delta (d0, u0)) = (d0, u0) :=
  LeanPool.EquivalencePrincipleInterface.pair_step_curvature

public theorem closed_form_pair_evolution_challenge :
    ∀ (tau delta d0 u0 : Rat) (n : Nat),
    velAt tau delta d0 u0 n = u0 + n * tau * delta
    ∧ sepAt tau delta d0 u0 n
      = d0 + n * tau * u0
        + tau * tau * delta * (n * (n + 1) / 2)
    ∧ sepAt tau delta d0 0 n
      = d0 + tau * tau * delta * (n * (n + 1) / 2)
    ∧ sepAt tau 0 d0 u0 n = d0 + n * tau * u0
    ∧ sepAt tau 0 d0 0 n = d0
    ∧ (∀ m : Nat,
        stateAt tau delta d0 u0 (m + n)
          = stateAt tau delta
              (sepAt tau delta d0 u0 m)
              (velAt tau delta d0 u0 m) n) :=
  LeanPool.EquivalencePrincipleInterface.closed_form_pair_evolution

public theorem modified_energy_invariant_challenge :
    ∀ {tau delta d0 u0 : Rat} (_htau : tau ≠ 0)
    (n : Nat),
    energyAt tau delta d0 u0 n
      = u0 * u0 - 2 * delta * d0
    ∧ energyAt tau delta d0 u0 (n + 1)
      = energyAt tau delta d0 u0 n
    ∧ velAt tau delta d0 u0 n - n * tau * delta = u0
    ∧ delta = (displacementCurvature tau delta d0 u0 n) / (tau * tau) :=
  LeanPool.EquivalencePrincipleInterface.modified_energy_invariant

public theorem driven_separation_attainment_challenge :
    ∀ {tau d0 u0 target : Rat} (_htau : tau ≠ 0)
    {n : Nat} (_hn : 0 < n),
    sepAt tau (driveDelta tau d0 u0 target n) d0 u0 n
      = target
    ∧ (∀ delta : Rat,
        sepAt tau delta d0 u0 n = target
        → delta = driveDelta tau d0 u0 target n)
    ∧ (∀ delta : Rat,
        sepAt tau delta d0
            ((target - d0
              - tau * tau * delta * (n * (n + 1) / 2))
              / (n * tau)) n = target)
    ∧ (∀ delta u : Rat,
        sepAt tau delta d0 u n = target
        → u = (target - d0
            - tau * tau * delta * (n * (n + 1) / 2))
            / (n * tau)) :=
  LeanPool.EquivalencePrincipleInterface.driven_separation_attainment

public theorem driven_coupling_attainment_challenge :
    ∀ {g h tau d0 u0 target c1 c2 eta : Rat}
    (_hg : g ≠ 0) (_hh : h ≠ 0) (_htau : tau ≠ 0)
    {n : Nat} (_hn : 0 < n)
    (_hden : 2 * (c1 - c2) - eta * (c1 + c2) ≠ 0)
    (_hden2 : 2 + driveHesitance eta c1 c2 * (c1 + c2)
      ≠ 0),
    sepAt tau
        (diffAccel g h
          (c2 + driveDelta tau d0 u0 target n / (g * h))
          c2)
        d0 u0 n = target
    ∧ (∀ c : Rat,
        sepAt tau (diffAccel g h c c2) d0 u0 n = target
        → c = c2
            + driveDelta tau d0 u0 target n / (g * h))
    ∧ eotvos g (driveHesitance eta c1 c2) c1 c2 = eta
    ∧ (∀ h' : Rat, 2 + h' * (c1 + c2) ≠ 0
        → eotvos g h' c1 c2 = eta
        → h' = driveHesitance eta c1 c2) :=
  LeanPool.EquivalencePrincipleInterface.driven_coupling_attainment

public theorem eventual_separation_exceedance_challenge :
    ∀ {tau delta d0 u0 : Rat} (_htau : tau ≠ 0),
    (∀ B : Rat, 0 < delta
      → ∃ n : Nat, B < sepAt tau delta d0 u0 n)
    ∧ (∀ B : Rat, delta < 0
      → ∃ n : Nat, sepAt tau delta d0 u0 n < B)
    ∧ (∀ n : Nat, sepAt tau 0 d0 0 n = d0)
    ∧ (∀ target : Rat, target ≠ d0 → ∀ n : Nat,
        sepAt tau 0 d0 0 n ≠ target) :=
  LeanPool.EquivalencePrincipleInterface.eventual_separation_exceedance

public theorem null_fall_attainment_challenge :
    ∀ {tau delta d0 u0 : Rat} (_htau : 0 < tau)
    (_hdelta : delta ≠ 0),
    (∀ n : Nat, sepAt tau 0 d0 u0 n
      = d0 + n * tau * u0)
    ∧ (∀ B : Rat, 0 < u0
      → ∃ n : Nat, B < sepAt tau 0 d0 u0 n)
    ∧ (∀ n : Nat, sepAt tau delta d0 0 n = d0
      → n = 0)
    ∧ (∀ n : Nat,
        sepAt tau delta d0 u0 n - sepAt tau 0 d0 u0 n
          = tau * tau * delta * (n * (n + 1) / 2)) :=
  LeanPool.EquivalencePrincipleInterface.null_fall_attainment

public theorem width_coupling_regimes_challenge :
    ∀ {g sigma H c1 c2 : Rat} (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hc : c2 < c1)
    (_hb : ∀ s : Rat, 0 ≤ s
      → 0 < 2 + hesitance s H * (c1 + c2)),
    eotvos g (hesitance 0 H) c1 c2 = 0
    ∧ eotvos g (hesitance sigma H) c1 c1 = 0
    ∧ (hesitance sigma H < 1 / 2 ↔ sigma < H)
    ∧ (hesitance sigma H = 1 / 2 ↔ sigma = H)
    ∧ (1 / 2 < hesitance sigma H ↔ H < sigma)
    ∧ eotvos g (hesitance sigma H) c1 (-c1)
      = 2 * hesitance sigma H * c1
    ∧ (∀ s2 : Rat, sigma < s2
        → eotvos g (hesitance sigma H) c1 c2
          < eotvos g (hesitance s2 H) c1 c2) :=
  LeanPool.EquivalencePrincipleInterface.width_coupling_regimes

public theorem eotvos_bound_saturation_challenge :
    ∀ {g sigma H c1 c2 : Rat} (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hc : c2 < c1) (_hsum : 0 < c1 + c2)
    (_hc1 : 0 ≤ c1) (_hc1' : c1 ≤ 1)
    (_hc2 : 0 ≤ c2) (_hc2' : c2 ≤ 1),
    Rat.abs (eotvos g (hesitance sigma H) c1 c2) < 1
    ∧ eotvos g (hesitance sigma H) c1 c2
      < hesitance sigma H * (c1 - c2)
    ∧ eotvos g (hesitance sigma H) c1 c2
      < 2 * (c1 - c2) / (c1 + c2)
    ∧ Rat.abs (diffAccel g (hesitance sigma H) c1 c2)
      ≤ g * Rat.abs (c1 - c2)
    ∧ 0 < eotvos g (hesitance sigma H) c1 c2 :=
  LeanPool.EquivalencePrincipleInterface.eotvos_bound_saturation

public theorem readout_obstructions_challenge :
    ∀ (tau d0 u0 : Rat) (n : Nat),
    diffAccel 2 (1 / 2) 1 0 = diffAccel 1 1 1 0
    ∧ sepAt tau (diffAccel 2 (1 / 2) 1 0) d0 u0 n
      = sepAt tau (diffAccel 1 1 1 0) d0 u0 n
    ∧ (∀ g h c1 c2 t : Rat,
        sepAt tau (diffAccel g h (c1 + t) (c2 + t))
            d0 u0 n
          = sepAt tau (diffAccel g h c1 c2) d0 u0 n)
    ∧ eotvos 1 (1 / 2) 1 0 ≠ eotvos 1 (1 / 2) 2 1
    ∧ accel 2 (1 / 2) 0 = accel 1 (1 / 2) 2
    ∧ eotvos 1 (1 / 2) 1 (-1)
      = eotvos 1 (1 / 4) 2 (-2) :=
  LeanPool.EquivalencePrincipleInterface.readout_obstructions

public theorem falsification_kill_criteria_challenge :
    ∀ {tau g sigma H c1 c2 c3 d0 u0 : Rat}
    (_htau : tau ≠ 0) (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hden : 0 < 2 + hesitance sigma H * (c1 + c2))
    (n : Nat),
    (eotvos g (hesitance sigma H) c1 c2 = 0
      ↔ sigma = 0 ∨ c1 = c2)
    ∧ (0 < displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n
      ↔ c2 < c1)
    ∧ diffAccel g (hesitance sigma H) c1 c2
        + diffAccel g (hesitance sigma H) c2 c3
      = diffAccel g (hesitance sigma H) c1 c3
    ∧ (∀ t : Rat, t ≠ 0
        → eotvos (t * g) (hesitance sigma H) c1 c2
          = eotvos g (hesitance sigma H) c1 c2)
    ∧ (∀ m : Nat,
        (sepAt tau
              (diffAccel g (hesitance sigma H) c1 c2)
              d0 u0 n
            - sepAt tau 0 d0 u0 n)
            * (m * (m + 1))
          = (sepAt tau
                (diffAccel g (hesitance sigma H) c1 c2)
                d0 u0 m
              - sepAt tau 0 d0 u0 m)
            * (n * (n + 1))) :=
  LeanPool.EquivalencePrincipleInterface.falsification_kill_criteria

public theorem capstone_equivalence_principle_interface_challenge :
    ∀ {tau g sigma H c1 c2 d0 u0 target : Rat}
    (_htau : tau ≠ 0) (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hc : c2 < c1) (_hsum : 0 < c1 + c2)
    (_hc1 : 0 ≤ c1) (_hc1' : c1 ≤ 1)
    (_hc2 : 0 ≤ c2) (_hc2' : c2 ≤ 1)
    {n : Nat} (_hn : 0 < n),
    eotvos g (hesitance 0 H) c1 c2 = 0
    ∧ 0 < eotvos g (hesitance sigma H) c1 c2
    ∧ sepAt tau
          (diffAccel g (hesitance sigma H) c1 c2)
          d0 u0 n
        = d0 + n * tau * u0
          + tau * tau
            * diffAccel g (hesitance sigma H) c1 c2
            * (n * (n + 1) / 2)
    ∧ sepAt tau
          (diffAccel g (hesitance sigma H)
            (c2 + driveDelta tau d0 u0 target n
              / (g * hesitance sigma H))
            c2)
          d0 u0 n = target
    ∧ (∀ B : Rat, ∃ m : Nat,
        B < sepAt tau
          (diffAccel g (hesitance sigma H) c1 c2)
          d0 u0 m)
    ∧ Rat.abs (eotvos g (hesitance sigma H) c1 c2) < 1
    ∧ diffAccel 2 (1 / 2) 1 0 = diffAccel 1 1 1 0 :=
  LeanPool.EquivalencePrincipleInterface.capstone_equivalence_principle_interface

public theorem physical_eotvos_fixed_couplings_iff_challenge :
    ∀ {g H c1 c2 : Rat} (_hg : 0 < g) (_hH : 0 < H)
    (_hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (eta : Rat),
    (∃ sigma : Rat, 0 ≤ sigma ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      (c1 = c2 ∧ eta = 0) ∨
        (c2 < c1 ∧ 0 ≤ eta ∧ eta < eotvosWidthLimit c1 c2) ∨
        (c1 < c2 ∧ eotvosWidthLimit c1 c2 < eta ∧ eta ≤ 0) :=
  LeanPool.EquivalencePrincipleInterface.physical_eotvos_fixed_couplings_iff

public theorem physical_eotvos_unit_couplings_iff_challenge :
    ∀ {g H : Rat} (_hg : 0 < g) (_hH : 0 < H) (eta : Rat),
    (∃ sigma c1 c2 : Rat, AdmissiblePair sigma c1 c2 ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      -(2 / 3 : Rat) < eta ∧ eta < 2 / 3 :=
  LeanPool.EquivalencePrincipleInterface.physical_eotvos_unit_couplings_iff

public theorem physical_readouts_identify_accelerations_challenge :
    ∀ {g H tau d0 u0 sigma c1 c2 eta curvature : Rat}
    (_hg : 0 < g) (_hH : 0 < H) (_htau : tau ≠ 0) (_heta : eta ≠ 0)
    (_hadm : AdmissiblePair sigma c1 c2) (_hreadout : eotvos g (hesitance sigma H) c1 c2 = eta)
    (n : Nat)
    (_hcurve : displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n =
      curvature),
    (accel g (hesitance sigma H) c1, accel g (hesitance sigma H) c2) =
      recoveredAccelerations tau eta curvature :=
  LeanPool.EquivalencePrincipleInterface.physical_readouts_identify_accelerations

public theorem physical_nonzero_readouts_feasible_iff_challenge :
    ∀ {g H tau d0 u0 eta curvature : Rat}
    (_hg : 0 < g) (_hH : 0 < H) (_htau : tau ≠ 0) (_heta : eta ≠ 0) (n : Nat),
    FeasiblePairReadouts g H tau d0 u0 eta curvature n ↔
      (g ≤ (recoveredAccelerations tau eta curvature).1 ∧
        (recoveredAccelerations tau eta curvature).1 < 2 * g) ∧
      (g ≤ (recoveredAccelerations tau eta curvature).2 ∧
        (recoveredAccelerations tau eta curvature).2 < 2 * g) :=
  LeanPool.EquivalencePrincipleInterface.physical_nonzero_readouts_feasible_iff

public theorem physical_zero_readout_feasible_iff_challenge :
    ∀ {g H tau d0 u0 curvature : Rat}
    (_hg : 0 < g) (_hH : 0 < H) (n : Nat),
    FeasiblePairReadouts g H tau d0 u0 0 curvature n ↔ curvature = 0 :=
  LeanPool.EquivalencePrincipleInterface.physical_zero_readout_feasible_iff

public theorem physical_readout_reconstruction_error_challenge :
    ∀ {g fieldBound H tau d0 u0 sigma c1 c2 measuredRatio measuredCurvature separation
      ratioError curvatureError : Rat}
    (_fieldPositive : 0 < g) (_fieldCeiling : g ≤ fieldBound) (_scalePositive : 0 < H)
    (_stepNonzero : tau ≠ 0) (_admissible : AdmissiblePair sigma c1 c2)
    (_ratioBudget : ratioError < separation) (_separated : separation ≤ |measuredRatio|)
    (n : Nat)
    (_ratioNoise : |measuredRatio - eotvos g (hesitance sigma H) c1 c2| ≤ ratioError)
    (_curvatureNoise :
      |measuredCurvature -
        displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n| ≤
        curvatureError),
    |(recoveredAccelerations tau measuredRatio measuredCurvature).1 -
        accel g (hesitance sigma H) c1| ≤
      accelerationReconstructionError fieldBound tau separation ratioError curvatureError ∧
    |(recoveredAccelerations tau measuredRatio measuredCurvature).2 -
        accel g (hesitance sigma H) c2| ≤
      accelerationReconstructionError fieldBound tau separation ratioError curvatureError :=
  LeanPool.EquivalencePrincipleInterface.physical_readout_reconstruction_error

public theorem restoring_force_stability_challenge :
    ∀ {tau stiffness : Rat}
    (_hstiffness : 0 < stiffness) (_hstep : tau * tau * stiffness < 4)
    (initial : Rat × Rat) (n : Nat),
    restoringEnergy tau stiffness (restoringOrbit tau stiffness initial n) =
      restoringEnergy tau stiffness initial ∧
    (restoringOrbit tau stiffness initial n).1 ^ 2 ≤ restoringEnergy tau stiffness initial /
      (stiffness * (1 - tau * tau * stiffness / 4)) ∧
    (restoringOrbit tau stiffness initial n).2 ^ 2 ≤ restoringEnergy tau stiffness initial /
      (1 - tau * tau * stiffness / 4) :=
  LeanPool.EquivalencePrincipleInterface.restoring_force_stability
