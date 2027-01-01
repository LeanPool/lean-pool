/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Maxwell.Maxwell
public import LeanPool.C19Maxwell.Radiation
public import LeanPool.C19Maxwell.Balance
public import LeanPool.C19Maxwell.BalancePackage
public import LeanPool.C19Maxwell.TauCetiComparison
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_vacuum_maxwell :
    ∀ (p : LeanEinstein.ApprovedLight.Probe),
      LeanEinstein.Stage2.CorkscrewMaxwell.LatticeMaxwell p :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell

public theorem problem_measured_fields :
    ∀ (p : LeanEinstein.ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3),
      LeanEinstein.Stage2.CorkscrewMaxwell.MeasuredFields p k t z j :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields

open LeanEinstein.Wave Filter Topology

public theorem problem_every_wavevector :
    ∀ (k : V), k ≠ 0 → ∀ (a b : ℝ), 0 < a → a ^ 2 + b ^ 2 ≤ 361 →
      ∃ m : Mode k, Radiation m ∧ electric m (Real.pi / 2) ≠ 0 ∧
        inner3 m.u m.u = a ^ 2 ∧ inner3 m.v m.v = b ^ 2 ∧ inner3 m.u m.v = 0 :=
  _root_.LeanEinstein.Wave.every_wavevector

public theorem problem_directed_transport :
    ∀ {d : V}, inner3 d d = 1 → ∀ {r : ℝ}, 0 < r → ∀ (m : Mode (scale r d)) (θ : ℝ),
      poynting m θ = scale (Real.sqrt 12 * energy m θ) d ∧
      momentum m θ = scale (energy m θ / Real.sqrt 12) d ∧
      (∀ i, inner3 d (stressFlux m i θ) = energy m θ * d i) :=
  _root_.LeanEinstein.Wave.directed_transport

public theorem problem_energy_limit :
    ∀ {k : V} (m : Mode k) (θ : ℝ) (n : ℕ) (i : Stage1Native.SharedAction.CubicSite),
      Tendsto (fun e => (siteKinetic m e n i + sitePotential m e n i) / e ^ 2)
        (𝓝[≠] 0) (𝓝 (energy m θ + energy m (θ - Real.pi / 2))) :=
  _root_.LeanEinstein.Wave.energy_limit

open LeanEinstein Stage1Native Stage1Native.SharedAction
open MaxwellPackets.Series MaxwellPackets.Balance

public theorem problem_compatible :
    ∀ {I : Type} {k : I → V} (m : (r : I) → Mode (k r)) (a : I → ℝ),
      Summable a → ∀ e : ℝ, Stage1.FreelyEvolves tick (state m a e) ↔
      ∀ n i, density ((state m a e (n + 1)).chi i) = 0 ∨
        density ((state m a e (n + 1)).chi i) = 361 :=
  _root_.MaxwellPackets.Series.compatible

public theorem problem_gap :
    ∀ (n : ℕ) (i : CubicSite),
      (∀ e, Stage1.FreelyEvolves tick (joined e)) ∧
      Tendsto (fun e => diagnostic (joined e) n i / e ^ 2 -
        (optical 0 + optical ![-Real.pi / 2, -Real.pi / 2, 0]))
        (𝓝[≠] 0) (𝓝 (51984 / 25)) :=
  _root_.MaxwellPackets.Balance.gap

public theorem problem_prepared_balance_polarization :
    ∀ {d : LeanEinstein.Wave.V} (f : Frame d) {r : ℝ} (_hr : 0 < r)
      (a b : ℝ) (_ha : 0 < a) (bound : a ^ 2 + b ^ 2 ≤ 361),
    let m := polarized f r a b bound
    Radiation m ∧
      (∀ θ, 0 ≤ energy m θ ∧
        energy m θ ^ 2 = 12 * inner3 (momentum m θ) (momentum m θ)) ∧
      (∀ θ, poynting m θ = scale (Real.sqrt 12 * energy m θ) d) ∧
      (∀ θ i, inner3 d (stressFlux m i θ) = energy m θ * d i) ∧
      (∀ θ,
        inner3 f.x (electric m θ) * inner3 f.y (electric m (θ + Real.pi / 2)) -
          inner3 f.y (electric m θ) * inner3 f.x (electric m (θ + Real.pi / 2)) =
            freq (scale r d) ^ 2 * a * b) :=
  _root_.LeanEinstein.Wave.prepared_balance_polarization

open LeanEinstein LeanEinstein.Stage2.CorkscrewMaxwell Stage1Native Stage1Native.SharedAction
  LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison Matrix MvPolynomial

public theorem problem_tauceti_native_history_to_independent_symbol :
    ∀ (p : ApprovedLight.Probe) (k t z : ℝ),
      Stage1.FreelyEvolves h (Corkscrew.history 1 p.hand (Real.sqrt 360) k (phaseAdvance k)) ∧
      (∀ j, MeasuredFields p k t z j) ∧
      (∀ j, -deriv (fun s => potential p k s z j) t = electricField p k t z j) ∧
      axialCurl (potential p k t) z = magneticField p k t z ∧
      residual k (fun i => C (nativeAmplitude p k t z i)) = 0 :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_history_to_independent_symbol

public theorem problem_tauceti_native_symbol_gauge_shift :
    ∀ (p : ApprovedLight.Probe) (k t z r : ℝ),
      residual k ((fun i => C (nativeAmplitude p k t z i)) +
      (C r : MvPolynomial (Fin 4) ℝ) • TauCeti.raisedCovector inverseMetric) = 0 :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_gauge_shift

public theorem problem_tauceti_native_symbol_nonzero :
    nativeAmplitude ApprovedLight.Probe.right 1 0 0 1 = 1 ∧
      0 < electricField ApprovedLight.Probe.right 1 0 0 1 :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_nonzero

public theorem problem_tauceti_trial_symbol_iff_vacuum_laws :
    ∀ (p : ApprovedLight.Probe) (ω k t z : ℝ),
      (∀ i : Fin 4, MvPolynomial.eval (trialCovector ω k)
      ((TauCeti.maxwellSymbol inverseMetric *ᵥ
        (fun j => C (trialAmplitude p ω k t z j))) i) = 0) ↔
    (deriv (fun s => trialE p ω k t s 2) z = 0 ∧
      deriv (fun s => trialB p ω k t s 2) z = 0 ∧
      (∀ j, deriv (fun s => trialB p ω k s z j) t = -axialCurl (trialE p ω k t) z j) ∧
      (∀ j, deriv (fun s => trialE p ω k s z j) t = 12 * axialCurl (trialB p ω k t) z j)) :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.trial_symbol_iff_vacuum_laws

public theorem problem_tauceti_trial_offshell_nonzero :
    MvPolynomial.eval (trialCovector 1 0)
      ((TauCeti.maxwellSymbol inverseMetric *ᵥ
        (fun j => C (trialAmplitude ApprovedLight.Probe.right 1 0 0 0 j))) 1) = 1 :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.trial_offshell_nonzero

public theorem problem_tauceti_native_symbol_implies_four_laws :
    ∀ (p : ApprovedLight.Probe) (k t z : ℝ),
      ContinuumMaxwell p k t z :=
  _root_.LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison.native_symbol_implies_four_laws
