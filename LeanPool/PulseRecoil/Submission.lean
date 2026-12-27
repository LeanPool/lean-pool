/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.PulseRecoil.Basic
public import LeanPool.PulseRecoil.EnergyBounds
public import LeanPool.PulseRecoil.Falsification
public import LeanPool.PulseRecoil.Momentum
public import LeanPool.PulseRecoil.Recoil

namespace LeanPool.PulseRecoil

challenge_pair

theorem segment_force_telescope_challenge : ∀ (k : Rat) (u : Nat → Rat) (a n : Nat),
    segSum (siteForce k u) a n = bond k u (a + n) - bond k u a := segment_force_telescope

theorem segment_momentum_step_challenge : ∀ (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat),
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n
    + dt * (bond k u (a + n) - bond k u a) := segment_momentum_step

theorem free_end_conservation_challenge : ∀ (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat)
    (_hleft : bond k u a = 0)
    (_hright : bond k u (a + n) = 0),
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n :=
  free_end_conservation

theorem iterated_free_end_conservation_challenge : ∀ (P L R : Nat → Rat) (dt : Rat)
    (_hstep : ∀ t, P (t + 1) = P t + dt * (R t - L t))
    (_hfree : ∀ t, L t = 0 ∧ R t = 0) (t : Nat),
    P t = P 0 := iterated_free_end_conservation

theorem fixed_end_momentum_exchange_challenge : ∀ (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat) (_hdt : 0 < dt),
    segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n
    = dt * (bond k u (a + n) - bond k u a)
    ∧ (bond k u (a + n) < bond k u a → segSum (stepMomentumSucc p dt k u) a n
    < segSum (fun i => p (i + 1)) a n)
    ∧ (bond k u a < bond k u (a + n) → segSum (fun i => p (i + 1)) a n
    < segSum (stepMomentumSucc p dt k u) a n)
    ∧ (bond k u (a + n) = bond k u a → segSum (stepMomentumSucc p dt k u) a n
    = segSum (fun i => p (i + 1)) a n) := fixed_end_momentum_exchange

theorem momentum_leak_bound_challenge : ∀ (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat)
    (B : Rat) (_hdt : 0 ≤ dt)
    (_hleft : absRat (bond k u a) ≤ B)
    (_hright : absRat (bond k u (a + n)) ≤ B),
    absRat (segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n)
    ≤ absRat dt * (absRat (bond k u (a + n)) + absRat (bond k u a))
    ∧ absRat (segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n)
    ≤ 2 * dt * B := momentum_leak_bound

theorem recoil_momentum_balance_challenge : ∀ (P0 pulse M : Rat) (_hM : M ≠ 0),
    pulse + (P0 - pulse) = P0
    ∧ M * ((P0 - pulse) / M) = P0 - pulse
    ∧ (P0 = 0 → M * recoilVelocity pulse M = -pulse)
    ∧ (P0 = 0 → pulse + M * recoilVelocity pulse M = 0) := recoil_momentum_balance

theorem recoil_velocity_eq_challenge : ∀ (pulse M : Rat) (_hM : M ≠ 0),
    recoilVelocity pulse M = -(pulse / M)
    ∧ M * recoilVelocity pulse M = -pulse
    ∧ (recoilVelocity pulse M = 0 ↔ pulse = 0)
    ∧ pulse = -(M * recoilVelocity pulse M) := recoil_velocity_eq

theorem recoil_sign_direction_challenge : ∀ (pulse M : Rat) (_hM : 0 < M),
    (0 < pulse → recoilVelocity pulse M < 0)
    ∧ (pulse < 0 → 0 < recoilVelocity pulse M)
    ∧ (pulse = 0 → recoilVelocity pulse M = 0)
    ∧ (0 < pulse → pulse * recoilVelocity pulse M < 0) := recoil_sign_direction

theorem recoil_energy_eq_challenge : ∀ (pulse M : Rat) (_hM : 0 < M),
    recoilEnergy pulse M = pulse * pulse / (2 * M)
    ∧ recoilEnergy pulse M = (1 / 2) * M * (recoilVelocity pulse M
    * recoilVelocity pulse M)
    ∧ 0 ≤ recoilEnergy pulse M
    ∧ (0 < recoilEnergy pulse M ↔ pulse ≠ 0) := recoil_energy_eq

theorem recoil_scaling_challenge : ∀ (pulse M t : Rat) (_hM : M ≠ 0),
    recoilVelocity (2 * pulse) M
    = 2 * recoilVelocity pulse M
    ∧ recoilEnergy (2 * pulse) M = 4 * recoilEnergy pulse M
    ∧ recoilVelocity pulse (2 * M) = (1 / 2) * recoilVelocity pulse M
    ∧ recoilEnergy pulse (2 * M) = (1 / 2) * recoilEnergy pulse M
    ∧ recoilVelocity (t * pulse) M = t * recoilVelocity pulse M
    ∧ recoilEnergy (t * pulse) M = (t * t) * recoilEnergy pulse M := recoil_scaling

theorem weighted_cauchy_momentum_challenge : ∀ (m v : Nat → Rat) (a n : Nat)
    (_hm : ∀ i, 0 ≤ m i),
    segMomentum m v a n * segMomentum m v a n
    ≤ segMass m a n * segWeightedSq m v a n := weighted_cauchy_momentum

theorem kinetic_energy_lower_bound_challenge : ∀ (m v : Nat → Rat) (a n : Nat)
    (_hm : ∀ i, 0 ≤ m i)
    (_hM : 0 < segMass m a n),
    segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
    ≤ segKinetic m v a n := kinetic_energy_lower_bound

theorem energy_excess_decomposition_challenge : ∀ (m v : Nat → Rat)
    (a n : Nat) (_hM : segMass m a n ≠ 0),
    segKinetic m v a n = segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
    + (1 / 2) * segSum (fun i => m i * ((v i - segVelocity m v a n)
    * (v i - segVelocity m v a n))) a n := energy_excess_decomposition

theorem uniform_velocity_equality_challenge : ∀ (m : Nat → Rat)
    (V : Rat) (a n : Nat) (_hM : segMass m a n ≠ 0),
    segMomentum m (fun _ => V) a n = segMass m a n * V
    ∧ segKinetic m (fun _ => V) a n = (1 / 2) * segMass m a n * (V * V)
    ∧ segKinetic m (fun _ => V) a n = segMomentum m (fun _ => V) a n
    * segMomentum m (fun _ => V) a n
    / (2 * segMass m a n) := uniform_velocity_equality

theorem recoil_threshold_iff_challenge : ∀ (pulse M eps : Rat)
    (_hp : 0 ≤ pulse) (_hM : 0 < M) (_heps : 0 ≤ eps),
    (absRat (recoilVelocity pulse M) ≤ eps ↔ pulse ≤ eps * M)
    ∧ (eps < absRat (recoilVelocity pulse M) ↔ eps * M < pulse) := recoil_threshold_iff

theorem capstone_pulse_recoil_challenge : (∀ (k : Rat) (u : Nat → Rat) (a n : Nat),
      segSum (siteForce k u) a n = bond k u (a + n) - bond k u a)
    ∧ (∀ (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat),
        bond k u a = 0 → bond k u (a + n) = 0 →
        segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n)
    ∧ (∀ pulse M : Rat, M ≠ 0 → M * recoilVelocity pulse M = -pulse)
    ∧ (∀ pulse M : Rat, 0 < pulse → 0 < M → recoilVelocity pulse M < 0)
    ∧ (∀ pulse M : Rat, 0 < M → recoilEnergy pulse M = pulse * pulse / (2 * M)
        ∧ 0 ≤ recoilEnergy pulse M)
    ∧ (∀ pulse M : Rat, M ≠ 0 → recoilVelocity pulse (2 * M)
          = (1 / 2) * recoilVelocity pulse M)
    ∧ (∀ (m v : Nat → Rat) (a n : Nat), (∀ i, 0 ≤ m i) → 0 < segMass m a n →
        segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
          ≤ segKinetic m v a n)
    ∧ (∀ pulse M eps : Rat, 0 ≤ pulse → 0 < M → 0 ≤ eps →
        (absRat (recoilVelocity pulse M) ≤ eps ↔ pulse ≤ eps * M)) := capstone_pulse_recoil


end LeanPool.PulseRecoil
