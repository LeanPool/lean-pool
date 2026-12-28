/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Energy

/-!
# Falsification thresholds for evolved states

Candidate model only. Claims only what Lean proves.

Every threshold here is a statement about an evolved
state of the specified chain, so each one names the
-/

namespace LeanPool.PulseEvolution

public section

private theorem mass_ne_of_totalMass_pos {p : ChainParams} (h : 0 < totalMass p) :
    p.mass ≠ 0 := by
  intro hm
  simp [totalMass, hm] at h

theorem wrong_sign_impossible {p : ChainParams} (a pulse : Rat) {site : Nat} (hsite : site <
    p.sites) (hM : 0 < totalMass p) (hpulse : 0 < pulse) (t : Nat) :
    comVelocity p (evolve p (impulseState a site (-pulse / p.mass)) t) < 0 ∧ ¬ (0 ≤ comVelocity
    p (evolve p (impulseState a site (-pulse / p.mass)) t)) := by
  have hcom := (impulse_recoil_attainment a pulse hsite (mass_ne_of_totalMass_pos hM) t).2
  rw [hcom]
  have hsign := recoil_velocity_sign hpulse hM
  exact ⟨hsign, by grind⟩

theorem recoil_deviation_zero {p : ChainParams} (a pulse : Rat) {site : Nat} (hsite : site <
    p.sites) (hm : p.mass ≠ 0) (t : Nat) : absRat (comVelocity p (evolve p (impulseState a site
    (-pulse / p.mass)) t) - recoilVelocity pulse (totalMass p)) = 0 := by
  rw [(impulse_recoil_attainment a pulse hsite hm t).2]
  have h0 : recoilVelocity pulse (totalMass p)
      - recoilVelocity pulse (totalMass p) = 0 := by grind
  rw [h0]
  unfold absRat
  rw [ite_eq_left (by grind)]

/-- Main: sharp recoil-speed threshold. The evolved
centre-of-mass velocity after an impulse deposit is at
most `-eps` (recoil speed at least `eps` in the
negative direction) if and only if `eps * M ≤ pulse`.
Both directions are exact; a measured recoil speed
below `eps` with `eps * M ≤ pulse` falsifies the
deposit or the evolution, with no slack. -/
theorem recoil_threshold_iff {p : ChainParams} (a pulse eps : Rat) {site : Nat} (hsite : site <
    p.sites) (hM : 0 < totalMass p) (t : Nat) : comVelocity p (evolve p
    (impulseState a site (-pulse / p.mass)) t) ≤ -eps ↔ eps * totalMass p ≤ pulse := by
  have hcom := (impulse_recoil_attainment a pulse hsite (mass_ne_of_totalMass_pos hM) t).2
  rw [hcom]
  unfold recoilVelocity
  constructor
  · intro h
    by_cases hle : eps * totalMass p ≤ pulse
    · exact hle
    · exfalso
      have hlt : pulse / totalMass p < eps :=
        div_lt_of_lt_mul hM (by grind)
      grind
  · intro h
    have hle : eps ≤ pulse / totalMass p :=
      le_div_of_mul_le hM h
    grind

theorem recoil_speed_threshold {p : ChainParams} (a pulse eps : Rat) {site : Nat} (hsite : site
    < p.sites) (hM : 0 < totalMass p) (hpulse : 0 ≤ pulse) (t : Nat) : absRat
    (comVelocity p (evolve p (impulseState a site (-pulse / p.mass)) t)) ≤ eps ↔ pulse ≤ eps *
    totalMass p := by
  have hcom := (impulse_recoil_attainment a pulse hsite (mass_ne_of_totalMass_pos hM) t).2
  rw [hcom]
  have habs : absRat
      (recoilVelocity pulse (totalMass p)) = pulse / totalMass p := by
    unfold recoilVelocity
    rw [absRat_neg,
      absRat_of_nonneg (div_nonneg_of_nonneg hpulse hM)]
  rw [habs]
  constructor
  · intro h
    by_cases hle : pulse ≤ eps * totalMass p
    · exact hle
    · exfalso
      have hlt : eps < pulse / totalMass p :=
        lt_div_of_mul_lt hM (by grind)
      grind
  · intro h
    exact div_le_of_le_mul hM h

theorem mass_threshold {p : ChainParams} (a pulse eps : Rat) {site : Nat} (hsite : site <
    p.sites) (hM : 0 < totalMass p) (hpulse : 0 ≤ pulse) (heps : 0 < eps) (t :
    Nat) : absRat (comVelocity p (evolve p (impulseState a site (-pulse / p.mass)) t)) ≤ eps ↔
    pulse / eps ≤ totalMass p := by
  rw [recoil_speed_threshold a pulse eps hsite hM hpulse t]
  constructor
  · intro h
    exact div_le_of_le_mul heps (by grind)
  · intro h
    by_cases hle : pulse ≤ eps * totalMass p
    · exact hle
    · exfalso
      have hlt : totalMass p < pulse / eps :=
        lt_div_of_mul_lt heps (by grind)
      grind

theorem subfloor_energy_impossible {p : ChainParams} (s : ChainState) (hm : 0 < p.mass) (hk : 0
    ≤ p.stiffness) (hn : 0 < p.sites) (t : Nat) : ¬ energy p (evolve p s t) < momentum p s *
    momentum p s / (2 * totalMass p) := by
  have h := energy_floor_evolve s hm hk hn t
  grind

theorem modified_drift_impossible {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (t : Nat)
    : ¬ modifiedEnergy p (evolve p s t) ≠ modifiedEnergy p s := by
  rw [modified_energy_evolve_invariant s hm t]
  grind

theorem quiet_site_motion_impossible {p : ChainParams} (a vel : Rat) (t i : Nat) (hi : t < i) :
    ¬ (evolve p (impulseState a 0 vel) t).v i ≠ 0 := by
  have h := finite_propagation_impulse (p := p) a vel t i hi
  grind

theorem driven_deposit_exact {p : ChainParams} (s : ChainState) (G : Rat) (hm : p.mass ≠ 0) (hn
    : 0 < p.sites) (t : Nat) : absRat (momentum p (drivenEvolve p G s t) - momentum p s) = (t :
    Rat) * absRat p.dt * absRat G := by
  rw [momentum_drivenEvolve G s hm hn t]
  have hdiff : momentum p s + (t : Rat) * p.dt * G - momentum p s
      = (t : Rat) * (p.dt * G) := by grind
  rw [hdiff, absRat_mul, absRat_mul]
  have ht : absRat (t : Rat) = (t : Rat) :=
    absRat_of_nonneg (by exact_mod_cast Nat.zero_le t)
  rw [ht]; grind

theorem driven_deposit_bound {p : ChainParams} (s : ChainState) (G Gmax : Rat) (hm : p.mass ≠ 0)
    (hn : 0 < p.sites) (hG : absRat G ≤ Gmax) (t : Nat) : absRat (momentum p (drivenEvolve p G s
    t) - momentum p s) ≤ (t : Rat) * absRat p.dt * Gmax := by
  rw [driven_deposit_exact s G hm hn t]
  have hfactor : (0 : Rat) ≤ (t : Rat) * absRat p.dt :=
    Rat.mul_nonneg (by exact_mod_cast Nat.zero_le t)
      (absRat_nonneg _)
  have h := Rat.mul_le_mul_of_nonneg_left hG hfactor
  grind

theorem driven_attainment_needs_force {p : ChainParams} (s : ChainState) (pulse G Gmax : Rat)
    (hm : p.mass ≠ 0) (hn : 0 < p.sites) (hG : absRat G ≤ Gmax) (t : Nat) (hneed : (t : Rat) *
    absRat p.dt * Gmax < absRat (-pulse - momentum p s)) : momentum p (drivenEvolve p G s t) ≠
    -pulse := by
  intro hcontra
  have hbound := driven_deposit_bound s G Gmax hm hn hG t
  rw [hcontra] at hbound
  grind

theorem bond_eq_zero_of_force_zero {p : ChainParams} {s : ChainState} (hF : ∀ i : Nat, forceAt p
    s i = 0) : ∀ i : Nat, bondAt p s i = 0 := by
  intro i
  induction i with
  | zero =>
    have h := hF 0
    unfold forceAt at h
    have hprev : prevBond (bondAt p s) 0 = 0 := rfl
    rw [hprev] at h
    grind
  | succ i ih =>
    have h := hF (i + 1)
    unfold forceAt at h
    have hprev : prevBond (bondAt p s) (i + 1)
        = bondAt p s i := rfl
    rw [hprev, ih] at h
    grind

theorem flat_of_force_zero {p : ChainParams} {s : ChainState} (hk : p.stiffness ≠ 0) (hF : ∀ i :
    Nat, forceAt p s i = 0) : FlatOn p s := by
  intro i hi
  have hb := bond_eq_zero_of_force_zero hF i
  rw [bondAt_eq hi] at hb
  grind

theorem force_zero_iff_flat {p : ChainParams} {s : ChainState} (hk : p.stiffness ≠ 0) : (∀ i :
    Nat, forceAt p s i = 0) ↔ FlatOn p s := by
  constructor
  · exact flat_of_force_zero hk
  · intro hflat i
    unfold forceAt
    have hb : ∀ j : Nat, bondAt p s j = 0 := by
      intro j
      by_cases hj : j + 1 < p.sites
      · rw [bondAt_eq hj, hflat j hj]; grind
      · exact bondAt_of_absent hj
    rw [hb i]
    cases i with
    | zero =>
      have hprev : prevBond (bondAt p s) 0 = 0 := rfl
      rw [hprev]; grind
    | succ j =>
      have hprev : prevBond (bondAt p s) (j + 1)
          = bondAt p s j := rfl
      rw [hprev, hb j]; grind

/-- Concrete two-site witness, computed exactly. Chain
of two unit-mass sites, unit stiffness, unit step;
impulse velocity `-2` deposited at site `0` (pulse `2`,
total mass `2`, recoil velocity `-1`). After one step
the deposit has not yet spread: velocities `(-2, 0)`,
displacements `(-2, 0)`. After two steps the impulse
has handed over completely: velocities `(0, -2)`,
-/
theorem concrete_two_site_evolution : (evolve ⟨2, 1, 1, 1⟩ (impulseState 0 0 (-2)) 1).v 0 = -2 ∧
    (evolve ⟨2, 1, 1, 1⟩ (impulseState 0 0 (-2)) 1).v 1 = 0 ∧ (evolve ⟨2, 1, 1, 1⟩ (impulseState
    0 0 (-2)) 1).x 0 = -2 ∧ (evolve ⟨2, 1, 1, 1⟩ (impulseState 0 0 (-2)) 1).x 1 = 0 ∧ (evolve
    ⟨2, 1, 1, 1⟩ (impulseState 0 0 (-2)) 2).v 0 = 0 ∧ (evolve ⟨2, 1, 1, 1⟩ (impulseState 0 0
    (-2)) 2).v 1 = -2 ∧ (evolve ⟨2, 1, 1, 1⟩ (impulseState 0 0 (-2)) 2).x 0 = -2 ∧ (evolve ⟨2,
    1, 1, 1⟩ (impulseState 0 0 (-2)) 2).x 1 = -2 ∧ comVelocity ⟨2, 1, 1, 1⟩ (evolve ⟨2, 1, 1, 1⟩
    (impulseState 0 0 (-2)) 2) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [evolve, stepState, kickDriftWithForce, kickVelocity, forceAt, bondAt, bondDifference,
      stretchAt, prevBond, impulseState, comVelocity,
      momentum, totalMass, sumTo] <;> grind

/-- Main capstone: pulse evolution in one statement.
For a positive-mass, nonnegative-stiffness chain with
at least one site and a positive pulse, the impulse
deposit at site `0` evolves so that at every step `t`:
total momentum is exactly `-pulse`; centre-of-mass
velocity is exactly the recoil velocity `-pulse / M`
and strictly negative; no site past `t` has moved or
-/
theorem capstone_pulse_evolution {p : ChainParams} (a pulse : Rat) (hm : 0 < p.mass) (hk : 0 ≤
    p.stiffness) (hn : 0 < p.sites) (hpulse : 0 < pulse) (t : Nat) : momentum p (evolve p
    (impulseState a 0 (-pulse / p.mass)) t) = -pulse ∧ comVelocity p (evolve p (impulseState a 0
    (-pulse / p.mass)) t) = recoilVelocity pulse (totalMass p) ∧ comVelocity p (evolve p
    (impulseState a 0 (-pulse / p.mass)) t) < 0 ∧ (∀ i : Nat, t < i → (evolve p (impulseState a
    0 (-pulse / p.mass)) t).x i = a ∧ (evolve p (impulseState a 0 (-pulse / p.mass)) t).v i = 0)
    ∧ modifiedEnergy p (evolve p (impulseState a 0 (-pulse / p.mass)) t) = modifiedEnergy p
    (impulseState a 0 (-pulse / p.mass)) ∧ pulse * pulse / (2 * totalMass p) ≤ energy p (evolve
    p (impulseState a 0 (-pulse / p.mass)) t) ∧ (∀ s : ChainState, comVelocity p (evolve p s t)
    = recoilVelocity pulse (totalMass p) ↔ momentum p s = -pulse) := by
  have hm' : p.mass ≠ 0 := by grind
  have hM : totalMass p ≠ 0 := totalMass_ne_zero hm' (by omega)
  have hMpos : 0 < totalMass p := totalMass_pos hm hn
  have hatt := impulse_recoil_attainment a pulse (site := 0)
    (by omega) hm' t
  refine ⟨hatt.1, hatt.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hatt.2]
    exact recoil_velocity_sign hpulse hMpos
  · exact finite_propagation_impulse a _ t
  · exact modified_energy_evolve_invariant _ hm' t
  · have hfloor := energy_floor_evolve
      (impulseState a 0 (-pulse / p.mass)) hm hk hn t
    have hmom : momentum p (impulseState a 0
        (-pulse / p.mass)) = -pulse := by
      rw [momentum_impulse a _ (by omega)]; grind
    rw [hmom] at hfloor
    have heq : -pulse * -pulse / (2 * totalMass p)
        = pulse * pulse / (2 * totalMass p) := by grind
    rw [heq] at hfloor
    exact hfloor
  · intro s
    exact recoil_attainment_iff s pulse hM t

end

end LeanPool.PulseEvolution
