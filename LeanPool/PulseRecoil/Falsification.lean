/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseRecoil.EnergyBounds

/-!
# Falsification thresholds for pulse recoil
 Candidate model only. Claims only what Lean proves.
 A candidate model earns its keep by stating what
would kill it. For pulse recoil on the specified
chain, the kill criteria are exact thresholds, not
impressions: recoil speed at most `eps` iff pulse
momentum at most `eps * M`; a block recoiling in
the same direction as a positive pulse, or not
recoiling at all, contradicts balance; doubling
the block mass must exactly halve recoil velocity,
so any other measured ratio kills the rigid-block
reading; segment momentum drift beyond the
end-tension leak bound kills the free-end or
bounded-tension assumption; kinetic energy below
the momentum floor `P^2 / (2 * M)` is impossible
for any site velocities, so observing it kills
the segment accounting itself. Each threshold is
an iff or an exact ratio where the model allows
one, so the boundary between pass and fail has no slack to hide in.
 Overlap fence: thresholds for recoil and momentum,
not for a reflection law. Background and credits
are in `Basic`: main paper Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source; C19 foundation Greg D.
Partin (c19-core), credited distinctly, not a
coauthor, no derivation from C19 claimed.
-/

namespace LeanPool.PulseRecoil

public section

/-! ## Recoil speed thresholds -/

/-- Main: exact recoil-speed threshold. For a
nonnegative pulse momentum, positive block mass,
and tolerance `eps ≥ 0`, recoil speed is at most
`eps` iff pulse momentum is at most `eps * M`,
and recoil speed exceeds `eps` iff pulse momentum
exceeds `eps * M`. The threshold is sharp in both
directions: no slack on either side. -/
theorem recoil_threshold_iff (pulse M eps : Rat)
    (hp : 0 ≤ pulse) (hM : 0 < M) (heps : 0 ≤ eps) :
    (absRat (recoilVelocity pulse M) ≤ eps ↔ pulse ≤ eps * M)
    ∧ (eps < absRat (recoilVelocity pulse M) ↔ eps * M < pulse) := by
  have _heps := heps
  rw [recoil_abs_velocity hM, absRat_of_nonneg hp]
  constructor
  · exact div_le_iff_of_pos hM
  · constructor
    · intro h
      rw [Rat.lt_div_iff hM] at h
      grind
    · intro h
      rw [Rat.lt_div_iff hM]
      grind

/-- Mass threshold form: at positive tolerance,
recoil speed is at most `eps` iff block mass is
at least `pulse / eps`. A lighter block than that
must recoil faster than tolerance; there is no
mass below the threshold that passes. -/
theorem recoil_mass_threshold {pulse M eps : Rat}
    (hp : 0 ≤ pulse) (hM : 0 < M) (heps : 0 < eps) :
    absRat (recoilVelocity pulse M) ≤ eps ↔ pulse / eps ≤ M := by
  have h := (recoil_threshold_iff pulse M eps hp hM (show (0:Rat) ≤ eps by grind)).1
  rw [h]
  constructor
  · intro hle
    rw [div_le_iff_of_pos heps]
    grind
  · intro hle
    have hmul := Rat.mul_le_mul_of_nonneg_right hle (show (0:Rat) ≤ eps by grind)
    have heq : pulse / eps * eps = pulse := by grind
    rw [heq] at hmul
    grind

/-- Pulse-energy threshold: a pulse of energy `E`
at speed `c` recoils a block of mass `M` at speed
at most `eps` iff `E ≤ eps * M * c`. In pulse
variables the kill line is a product of the three declared quantities. -/
theorem pulse_energy_threshold {E c M eps : Rat} (hE : 0 ≤ E) (hc : 0 < c) (hM : 0 < M)
    (heps : 0 ≤ eps) :
    absRat (recoilVelocity (pulseMomentum E c) M) ≤ eps ↔ E ≤ eps * M * c := by
  have hp : 0 ≤ pulseMomentum E c :=
    pulseMomentum_nonneg hE hc
  have h := (recoil_threshold_iff (pulseMomentum E c) M eps hp hM heps).1
  rw [h]
  unfold pulseMomentum
  constructor
  · intro hle
    have hmul := Rat.mul_le_mul_of_nonneg_right hle (show (0:Rat) ≤ c by grind)
    have heq : E / c * c = E := by grind
    rw [heq] at hmul
    grind
  · intro hle
    apply div_le_of_le_mul hc
    grind

/-! ## Sign and ratio kill criteria -/

/-- Wrong-direction recoil is impossible: a
positive pulse cannot leave a positive-mass block
moving in the positive direction, or at rest.
Observing either kills the balance reading. -/
theorem recoil_wrong_direction_impossible {pulse M vObs : Rat} (hp : 0 < pulse)
    (hM : 0 < M) (hobs : 0 ≤ vObs) :
    recoilVelocity pulse M ≠ vObs := by
  have hsign := (recoil_sign_direction pulse M hM).1 hp
  intro h
  rw [h] at hsign
  grind

theorem recoil_rest_impossible {pulse M : Rat} (hp : pulse ≠ 0) (hM : M ≠ 0) :
    recoilVelocity pulse M ≠ 0 := by
  have h := (recoil_velocity_eq pulse M hM).2.2.1
  grind

/-- Mass-doubling ratio is exactly one half: the
ratio of recoil velocity at double mass to recoil
velocity at the original mass is `1 / 2`, for any
nonzero pulse. A measured ratio different from
`1 / 2` cannot be the rigid-block recoil of this model, whatever the pulse was. -/
theorem mass_doubling_ratio {pulse M : Rat} (hp : pulse ≠ 0) (hM : M ≠ 0) :
    recoilVelocity pulse (2 * M) / recoilVelocity pulse M = 1 / 2 := by
  have hscale := (recoil_scaling pulse M 1 hM).2.2.1
  have hv : recoilVelocity pulse M ≠ 0 :=
    recoil_rest_impossible hp hM
  rw [hscale]
  grind

theorem mass_doubling_ratio_falsifies {pulse M r : Rat} (hp : pulse ≠ 0) (hM : M ≠ 0)
    (hr : r ≠ 1 / 2) :
    r ≠ recoilVelocity pulse (2 * M) / recoilVelocity pulse M := by
  rw [mass_doubling_ratio hp hM]
  exact fun h => hr h

/-- Pulse-doubling ratio is exactly two, and
energy ratio exactly four: the scaling signatures are rigid. -/
theorem pulse_doubling_ratios {pulse M : Rat} (hp : pulse ≠ 0) (hM : M ≠ 0) :
    recoilVelocity (2 * pulse) M / recoilVelocity pulse M = 2
    ∧ recoilEnergy (2 * pulse) M / recoilEnergy pulse M = 4 := by
  have hscale := recoil_scaling pulse M 1 hM
  have hv : recoilVelocity pulse M ≠ 0 :=
    recoil_rest_impossible hp hM
  have hE : recoilEnergy pulse M ≠ 0 := by
    have h : recoilEnergy pulse M = 0 ↔ pulse = 0 :=
      recoil_energy_zero_iff hM
    grind
  constructor
  · rw [hscale.1]; grind
  · rw [hscale.2.1]; grind

/-! ## Momentum leak and drift kill criteria -/

/-- Free-end drift is impossible: if both end
bonds are free, a step that changes segment
momentum contradicts the model. Any observed
nonzero change means the ends were not free or
the accounting is wrong; the theorem leaves no third option inside the model. -/
theorem free_end_drift_impossible {p : Nat → Rat} {dt k : Rat} {u : Nat → Rat}
    {a n : Nat} (hleft : bond k u a = 0)
    (hright : bond k u (a + n) = 0) :
    segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n = 0 := by
  rw [free_end_conservation p dt k u a n hleft hright]
  grind

/-- Leak threshold: with end tensions bounded by
`B` and step `dt ≥ 0`, segment momentum change
beyond `2 * dt * B` in absolute value is
impossible. Observing it kills the tension bound, the step model, or both. -/
theorem leak_beyond_bound_impossible {p : Nat → Rat} {dt k B : Rat} {u : Nat → Rat}
    {a n : Nat} (hdt : 0 ≤ dt)
    (hleft : absRat (bond k u a) ≤ B)
    (hright : absRat (bond k u (a + n)) ≤ B) :
    absRat (segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n)
      ≤ 2 * dt * B :=
  (momentum_leak_bound p dt k u a n B hdt hleft hright).2

/-- Interior tensions cannot be blamed: segment
force depends only on end bonds, so a segment
whose end bonds are equal conserves momentum even
if interior bonds carry arbitrarily large tension.
Formally, equal ends conserve for every interior
displacement field with those ends. -/
theorem interior_tension_cannot_leak (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat) (hends : bond k u (a + n) = bond k u a) :
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n :=
  equal_end_conservation p dt k u a n hends

/-! ## Energy kill criteria -/

/-- Sub-floor kinetic energy is impossible: no
choice of site velocities gives a segment kinetic
energy below `P^2 / (2 * M)`. An observation below
the floor kills the mass, momentum, or energy
accounting, not merely a parameter value. -/
theorem sub_floor_energy_impossible {m v : Nat → Rat} {a n : Nat}
    (hm : ∀ i, 0 ≤ m i) (hM : 0 < segMass m a n) :
    ¬ segKinetic m v a n < segMomentum m v a n * segMomentum m v a n
          / (2 * segMass m a n) := by
  have h := kinetic_energy_lower_bound m v a n hm hM
  grind

/-- Excess energy measures non-rigidity exactly:
the gap between kinetic energy and the floor is
half the mass-weighted squared velocity deviation.
A measured gap therefore bounds internal motion
from both sides with no slack: gap zero iff rigid on every positive-mass site. -/
theorem excess_energy_gap {m v : Nat → Rat} {a n : Nat} (hm : ∀ i, 0 ≤ m i)
    (hM : segMass m a n ≠ 0) :
    segKinetic m v a n - segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
      = (1 / 2) * segSum (fun i => m i * ((v i - segVelocity m v a n)
              * (v i - segVelocity m v a n))) a n
    ∧ 0 ≤ segKinetic m v a n - segMomentum m v a n * segMomentum m v a n
          / (2 * segMass m a n) := by
  have hdecomp := energy_excess_decomposition m v a n hM
  constructor
  · grind
  · rw [show segKinetic m v a n
        - segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
      = (1 / 2) * segSum (fun i => m i * ((v i - segVelocity m v a n)
              * (v i - segVelocity m v a n))) a n by
        grind]
    have hnonneg := segShiftSq_nonneg (m := m) (v := v) (segVelocity m v a n) a n hm
    grind

/-- Recoil energy threshold: recoil energy at most
`Eps` iff `pulse^2 ≤ 2 * M * Eps`. The energy
kill line is exact and squared, no root needed. -/
theorem recoil_energy_threshold {pulse M Eps : Rat} (hM : 0 < M) :
    recoilEnergy pulse M ≤ Eps ↔ pulse * pulse ≤ 2 * M * Eps := by
  unfold recoilEnergy
  rw [div_le_iff_of_pos (by grind : (0:Rat) < 2 * M)]
  grind

/-! ## Capstone -/

/-- Main capstone: the pulse-recoil package in one
statement. Segment force telescopes to the end
bonds; free ends conserve segment momentum;
pulse and block momentum balance with recoil
velocity `-(pulse / M)` opposite in sign to a
positive pulse; recoil energy is `pulse^2/(2M)`;
doubling mass halves recoil velocity; segment
kinetic energy never falls below the momentum
floor; and recoil speed passes a tolerance iff
pulse momentum passes `eps * M`. Candidate model
only: the chain, pulse momentum `E / c`, and
thresholds are declared inputs, and no derivation from C19 dynamics is claimed. -/
theorem capstone_pulse_recoil : (∀ (k : Rat) (u : Nat → Rat) (a n : Nat),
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
        (absRat (recoilVelocity pulse M) ≤ eps ↔ pulse ≤ eps * M)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u a n
    exact segment_force_telescope k u a n
  · intro p dt k u a n hl hr
    exact free_end_conservation p dt k u a n hl hr
  · intro pulse M hM
    exact (recoil_velocity_eq pulse M hM).2.1
  · intro pulse M hp hM
    exact (recoil_sign_direction pulse M hM).1 hp
  · intro pulse M hM
    have h := recoil_energy_eq pulse M hM
    exact ⟨h.1, h.2.2.1⟩
  · intro pulse M hM
    exact (recoil_scaling pulse M 1 hM).2.2.1
  · intro m v a n hm hM
    exact kinetic_energy_lower_bound m v a n hm hM
  · intro pulse M eps hp hM heps
    exact (recoil_threshold_iff pulse M eps hp hM heps).1

end

end LeanPool.PulseRecoil
