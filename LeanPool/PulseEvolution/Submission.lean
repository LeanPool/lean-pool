/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PulseEvolution.Attainment
public import LeanPool.PulseEvolution.Basic
public import LeanPool.PulseEvolution.Energy
public import LeanPool.PulseEvolution.Evolution
public import LeanPool.PulseEvolution.Falsification

/-! # Pulse evolution exercises

Each exercise states one main result of the project
with its full quantified type. -/

open LeanPool.PulseEvolution

challenge_pair

public theorem problem_momentum_evolve_preserved : ∀ {p : ChainParams} (s : ChainState) (t : Nat),
    momentum p (evolve p s t) = momentum p s :=
  momentum_evolve_preserved

public theorem problem_rigid_exact_evolution : ∀ {p : ChainParams} (a V : Rat) (_hM : totalMass p ≠ 0)
    (t : Nat), (∀ i : Nat, (evolve p (rigidState a V) t).x i = a + (t : Rat) * p.dt * V ∧
    (evolve p (rigidState a V) t).v i = V) ∧ comVelocity p (evolve p (rigidState a V) t) = V :=
  rigid_exact_evolution

public theorem problem_finite_propagation_impulse : ∀ {p : ChainParams} (a vel : Rat) (t : Nat), ∀ i :
    Nat, t < i → (evolve p (impulseState a 0 vel) t).x i = a ∧ (evolve p (impulseState a 0 vel)
    t).v i = 0 :=
  finite_propagation_impulse

public theorem problem_step_invertible : ∀ (p : ChainParams) (s : ChainState), (∀ i : Nat, (stepState p
    (invStepState p s)).x i = s.x i ∧ (stepState p (invStepState p s)).v i = s.v i) ∧ (∀ i :
    Nat, (invStepState p (stepState p s)).x i = s.x i ∧ (invStepState p (stepState p s)).v i =
    s.v i) :=
  step_invertible

public theorem problem_affine_prestress_end_forces : ∀ {p : ChainParams} (a d V : Rat), (∀ i : Nat, 0 <
    i → i + 1 < p.sites → forceAt p (affineState a d V) i = 0) ∧ (1 < p.sites → forceAt p
    (affineState a d V) 0 = p.stiffness * d) ∧ (∀ j : Nat, j + 2 = p.sites → forceAt p
    (affineState a d V) (j + 1) = -(p.stiffness * d)) ∧ (1 < p.sites → p.stiffness * d ≠ 0 →
    p.dt ≠ 0 → p.mass ≠ 0 → (stepState p (affineState a d V)).v 0 ≠ V) :=
  affine_prestress_end_forces

public theorem problem_impulse_recoil_attainment : ∀ {p : ChainParams} (a pulse : Rat) {site : Nat}
    (_hsite : site < p.sites) (_hm : p.mass ≠ 0) (t : Nat), momentum p (evolve p (impulseState a
    site (-pulse / p.mass)) t) = -pulse ∧ comVelocity p (evolve p (impulseState a site (-pulse /
    p.mass)) t) = recoilVelocity pulse (totalMass p) :=
  impulse_recoil_attainment

public theorem problem_attainment_nonunique : ∀ {p : ChainParams} (a pulse : Rat) (_hn : 1 < p.sites)
    (_hm : p.mass ≠ 0) (_hpulse : pulse ≠ 0) (t : Nat), comVelocity p (evolve p (rigidState a
    (recoilVelocity pulse (totalMass p))) t) = recoilVelocity pulse (totalMass p) ∧ comVelocity
    p (evolve p (impulseState a 0 (-pulse / p.mass)) t) = recoilVelocity pulse (totalMass p) ∧
    (rigidState a (recoilVelocity pulse (totalMass p))).v 1 ≠ (impulseState a 0 (-pulse /
    p.mass)).v 1 :=
  attainment_nonunique

public theorem problem_recoil_attainment_iff : ∀ {p : ChainParams} (s : ChainState) (pulse : Rat) (_hM :
    totalMass p ≠ 0) (t : Nat), comVelocity p (evolve p s t) = recoilVelocity pulse (totalMass
    p) ↔ momentum p s = -pulse :=
  recoil_attainment_iff

public theorem problem_driven_recoil_attainment : ∀ {p : ChainParams} (s : ChainState) (pulse : Rat)
    (_hm : p.mass ≠ 0) (_hn : 0 < p.sites) {t : Nat} (_ht : (t : Rat) ≠ 0) (_hdt : p.dt ≠ 0), ∃ G :
    Rat, G = (-pulse - momentum p s) / ((t : Rat) * p.dt) ∧ momentum p (drivenEvolve p G s t) =
    -pulse ∧ comVelocity p (drivenEvolve p G s t) = recoilVelocity pulse (totalMass p) :=
  driven_recoil_attainment

public theorem problem_impulse_energy_excess : ∀ {p : ChainParams} (a pulse : Rat) {site : Nat} (_hsite
    : site < p.sites) (_hm : 0 < p.mass) (_hn : 0 < p.sites), kinetic p (impulseState a site
    (-pulse / p.mass)) = (p.sites : Rat) * (pulse * pulse / (2 * totalMass p)) ∧ (1 < p.sites →
    pulse ≠ 0 → pulse * pulse / (2 * totalMass p) < kinetic p (impulseState a site (-pulse /
    p.mass))) :=
  impulse_energy_excess

public theorem problem_energy_change_exact : ∀ {p : ChainParams} (s : ChainState) (_hm : p.mass ≠ 0),
    energy p (stepState p s) - energy p s = (p.dt * p.dt / 2) * (p.stiffness * bondDiffSq p
    (stepState p s).v) - (p.dt * p.dt / (2 * p.mass)) * forceSq p s :=
  energy_change_exact

public theorem problem_modified_energy_evolve_invariant : ∀ {p : ChainParams} (s : ChainState) (_hm :
    p.mass ≠ 0) (t : Nat), modifiedEnergy p (evolve p s t) = modifiedEnergy p s :=
  modified_energy_evolve_invariant

public theorem problem_energy_floor_iff_rigid : ∀ {p : ChainParams} (s : ChainState) (_hm : 0 < p.mass)
    (_hk : 0 < p.stiffness) (_hn : 0 < p.sites), energy p s = momentum p s * momentum p s / (2 *
    totalMass p) ↔ (∀ i : Nat, i < p.sites → s.v i = comVelocity p s) ∧ FlatOn p s :=
  energy_floor_iff_rigid

public theorem problem_recoil_threshold_iff : ∀ {p : ChainParams} (a pulse eps : Rat) {site : Nat}
    (_hsite : site < p.sites) (_hm : p.mass ≠ 0) (_hM : 0 < totalMass p) (t : Nat), comVelocity p
    (evolve p (impulseState a site (-pulse / p.mass)) t) ≤ -eps ↔ eps * totalMass p ≤ pulse :=
  recoil_threshold_iff

public theorem problem_capstone_pulse_evolution : ∀ {p : ChainParams} (a pulse : Rat) (_hm : 0 < p.mass)
    (_hk : 0 ≤ p.stiffness) (_hn : 0 < p.sites) (_hpulse : 0 < pulse) (t : Nat), momentum p (evolve
    p (impulseState a 0 (-pulse / p.mass)) t) = -pulse ∧ comVelocity p (evolve p (impulseState a
    0 (-pulse / p.mass)) t) = recoilVelocity pulse (totalMass p) ∧ comVelocity p (evolve p
    (impulseState a 0 (-pulse / p.mass)) t) < 0 ∧ (∀ i : Nat, t < i → (evolve p (impulseState a
    0 (-pulse / p.mass)) t).x i = a ∧ (evolve p (impulseState a 0 (-pulse / p.mass)) t).v i = 0)
    ∧ modifiedEnergy p (evolve p (impulseState a 0 (-pulse / p.mass)) t) = modifiedEnergy p
    (impulseState a 0 (-pulse / p.mass)) ∧ pulse * pulse / (2 * totalMass p) ≤ energy p (evolve
    p (impulseState a 0 (-pulse / p.mass)) t) ∧ (∀ s : ChainState, comVelocity p (evolve p s t)
    = recoilVelocity pulse (totalMass p) ↔ momentum p s = -pulse) :=
  capstone_pulse_evolution
