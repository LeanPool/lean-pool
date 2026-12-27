/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseRecoil.Momentum

/-!
# Pulse momentum and block recoil
 Candidate model only. Claims only what Lean proves.
 A light pulse of declared energy `E` at declared
speed `c` carries signed momentum `E / c`. When a
finite block of mass `M` emits, absorbs, or
reflects such a pulse, segment momentum balance
from `Momentum` leaves the block no choice: its
momentum changes by exactly the negative of what
the pulse carries away, so a block initially at
rest recoils at velocity `-(pulse / M)` with
kinetic energy `pulse^2 / (2 * M)`. This module
proves the balance, the velocity, the sign and
direction in all cases, the energy, and the exact
scaling: doubling pulse momentum doubles recoil
velocity and quadruples recoil energy; doubling
block mass halves both velocity magnitude and
energy. It also ties the block to the chain: a
rigid block of `n` sites of mass `m` each has mass
`n * m`, so recoil velocity falls as `1 / n`.
 Overlap fence: recoil and momentum, not a
reflection law. No reflection coefficient,
impedance ratio, cold front, or mode spectrum
appears here. Background and credits are in `Basic`: main paper Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source; C19 foundation Greg D.
Partin (c19-core), credited distinctly, not a
coauthor, no derivation from C19 claimed. The
pulse momentum `E / c` is a declared model input;
no value of `c`, and no claim that a physical
pulse in the source record carries exactly this momentum, is proved here.
-/

namespace LeanPool.PulseRecoil

public section

/-! ## The pulse momentum input -/

theorem pulseMomentum_eq (E c : Rat) : pulseMomentum E c = E / c := rfl

theorem pulseMomentum_pos {E c : Rat} (hE : 0 < E)
    (hc : 0 < c) : 0 < pulseMomentum E c := by
  unfold pulseMomentum
  exact div_pos_of_pos hE hc

theorem pulseMomentum_nonneg {E c : Rat} (hE : 0 ≤ E) (hc : 0 < c) :
    0 ≤ pulseMomentum E c := by
  unfold pulseMomentum
  exact div_nonneg_of_nonneg hE hc

theorem pulseMomentum_zero_energy (c : Rat) : pulseMomentum 0 c = 0 := by
  unfold pulseMomentum; grind

/-- Pulse momentum is linear in pulse energy:
twice the energy at the same speed, twice the
momentum, hence twice the recoil velocity. -/
theorem pulseMomentum_scaling_energy (t E c : Rat) : pulseMomentum (t * E) c
      = t * pulseMomentum E c := by
  unfold pulseMomentum; grind

/-- Pulse momentum is inverse in propagation
speed: a faster carrier of the same energy
carries less momentum in this declared model. -/
theorem pulseMomentum_double_speed (E c : Rat) : pulseMomentum E (2 * c)
      = (1 / 2) * pulseMomentum E c := by
  unfold pulseMomentum; grind

theorem pulseMomentum_recover_energy {E c : Rat}
    (hc : c ≠ 0) : pulseMomentum E c * c = E := by
  unfold pulseMomentum; grind

/-! ## Momentum balance of pulse and block -/

/-- Main: pulse plus block momentum is conserved
exactly. A block of mass `M` with initial momentum
`P0` that gives signed momentum `pulse` to a pulse
ends with block momentum `P0 - pulse` and block
velocity `(P0 - pulse) / M`; pulse momentum plus
final block momentum equals `P0`. From rest, the block carries exactly `-pulse`. -/
theorem recoil_momentum_balance (P0 pulse M : Rat) (hM : M ≠ 0) :
    pulse + (P0 - pulse) = P0
    ∧ M * ((P0 - pulse) / M) = P0 - pulse
    ∧ (P0 = 0 → M * recoilVelocity pulse M = -pulse)
    ∧ (P0 = 0 → pulse + M * recoilVelocity pulse M = 0) := by
  unfold recoilVelocity
  refine ⟨by grind, by grind, ?_, ?_⟩ <;> intro _
  · grind
  · grind

/-- Main: the recoil velocity itself. Mass times
recoil velocity is exactly `-pulse`; the velocity
is `-(pulse / M)`; it vanishes iff the pulse
momentum vanishes (for nonzero mass); and the
pulse momentum is recoverable from the recoil:
`pulse = -(M * v)`. No other velocity balances the books. -/
theorem recoil_velocity_eq (pulse M : Rat) (hM : M ≠ 0) :
    recoilVelocity pulse M = -(pulse / M)
    ∧ M * recoilVelocity pulse M = -pulse
    ∧ (recoilVelocity pulse M = 0 ↔ pulse = 0)
    ∧ pulse = -(M * recoilVelocity pulse M) := by
  unfold recoilVelocity
  refine ⟨rfl, by grind, ?_, by grind⟩
  constructor
  · intro h; grind
  · intro h; rw [h]; grind

/-- Uniqueness: any velocity whose block momentum
balances the pulse from rest is the recoil
velocity. There is no second, gentler recoil. -/
theorem recoil_velocity_unique {pulse M v : Rat} (hM : M ≠ 0) (h : M * v = -pulse) :
    v = recoilVelocity pulse M := by
  unfold recoilVelocity; grind

/-- Main: recoil sign and direction. A pulse
carrying positive momentum sends a positive-mass
block in the negative direction, and conversely;
zero pulse momentum means no recoil. The block
always moves opposite the pulse it emitted, in
the signed convention of this model. -/
theorem recoil_sign_direction (pulse M : Rat) (hM : 0 < M) :
    (0 < pulse → recoilVelocity pulse M < 0)
    ∧ (pulse < 0 → 0 < recoilVelocity pulse M)
    ∧ (pulse = 0 → recoilVelocity pulse M = 0)
    ∧ (0 < pulse → pulse * recoilVelocity pulse M < 0) := by
  unfold recoilVelocity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    have := div_pos_of_pos hp hM
    grind
  · intro hp
    have h : pulse / M < 0 := by
      rw [Rat.div_lt_iff hM]; grind
    grind
  · intro hp; rw [hp]; grind
  · intro hp
    have hdiv := div_pos_of_pos hp hM
    have hprod := Rat.mul_pos hp hdiv
    grind

theorem recoil_velocity_neg_pulse (pulse M : Rat) : recoilVelocity (-pulse) M
      = -recoilVelocity pulse M := by
  unfold recoilVelocity; grind

theorem recoil_abs_velocity {pulse M : Rat} (hM : 0 < M) :
    absRat (recoilVelocity pulse M) = absRat pulse / M := by
  unfold recoilVelocity
  rw [absRat_neg]
  by_cases hp : 0 ≤ pulse
  · rw [absRat_of_nonneg hp,
      absRat_of_nonneg (div_nonneg_of_nonneg hp hM)]
  · have hdiv : pulse / M ≤ 0 := by
      by_cases h : 0 < pulse / M
      · rw [Rat.lt_div_iff hM] at h; grind
      · grind
    rw [absRat_of_nonpos (show pulse ≤ 0 by grind), absRat_of_nonpos hdiv]
    grind

/-! ## Recoil energy -/

/-- Main: recoil energy three ways. It equals
`pulse^2 / (2 * M)`, it equals the block kinetic
energy `(1/2) * M * v^2` at the recoil velocity,
it is nonnegative for positive mass, and it is
strictly positive exactly when the pulse carries
nonzero momentum. Energy is the price of momentum
balance, and it is never negative. -/
theorem recoil_energy_eq (pulse M : Rat) (hM : 0 < M) :
    recoilEnergy pulse M = pulse * pulse / (2 * M)
    ∧ recoilEnergy pulse M = (1 / 2) * M * (recoilVelocity pulse M
          * recoilVelocity pulse M)
    ∧ 0 ≤ recoilEnergy pulse M
    ∧ (0 < recoilEnergy pulse M ↔ pulse ≠ 0) := by
  unfold recoilEnergy recoilVelocity
  refine ⟨rfl, by grind, ?_, ?_⟩
  · apply div_nonneg_of_nonneg (sq_nonneg pulse)
    grind
  · constructor
    · intro h hp
      rw [hp] at h; grind
    · intro hp
      apply div_pos_of_pos (sq_pos_of_ne hp)
      grind

theorem recoil_energy_zero_iff {pulse M : Rat} (hM : M ≠ 0) :
    recoilEnergy pulse M = 0 ↔ pulse = 0 := by
  unfold recoilEnergy
  constructor
  · intro h
    have hnum : pulse * pulse = 0 := by grind
    grind
  · intro h; rw [h]; grind

theorem recoil_energy_neg_pulse (pulse M : Rat) :
    recoilEnergy (-pulse) M = recoilEnergy pulse M := by
  unfold recoilEnergy; grind

/-- Recoil energy in pulse variables: a pulse of
energy `E` at speed `c` recoiling a block of mass
`M` costs the block `E^2 / (2 * M * c^2)`. -/
theorem recoil_energy_of_pulse (E c M : Rat) (hc : c ≠ 0) (hM : M ≠ 0) :
    recoilEnergy (pulseMomentum E c) M = E * E / (2 * M * (c * c)) := by
  unfold recoilEnergy pulseMomentum; grind

/-! ## Scaling in pulse momentum and block mass -/

/-- Main: recoil scaling, exact. Doubling the
pulse momentum doubles recoil velocity and
quadruples recoil energy; doubling the block mass
halves recoil velocity and halves recoil energy;
scaling pulse by `t` scales velocity by `t` and
energy by `t^2`. These are the ratios a
measurement must reproduce, with no free factor. -/
theorem recoil_scaling (pulse M t : Rat) (hM : M ≠ 0) : recoilVelocity (2 * pulse) M
      = 2 * recoilVelocity pulse M
    ∧ recoilEnergy (2 * pulse) M = 4 * recoilEnergy pulse M
    ∧ recoilVelocity pulse (2 * M) = (1 / 2) * recoilVelocity pulse M
    ∧ recoilEnergy pulse (2 * M) = (1 / 2) * recoilEnergy pulse M
    ∧ recoilVelocity (t * pulse) M = t * recoilVelocity pulse M
    ∧ recoilEnergy (t * pulse) M = (t * t) * recoilEnergy pulse M := by
  unfold recoilVelocity recoilEnergy
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Heavier block, gentler recoil: for a positive
pulse, recoil speed strictly decreases as block mass increases. -/
theorem recoil_speed_anti_mass {pulse M₁ M₂ : Rat}
    (hp : 0 < pulse) (h₁ : 0 < M₁) (h₂ : M₁ < M₂) :
    absRat (recoilVelocity pulse M₂) < absRat (recoilVelocity pulse M₁) := by
  rw [recoil_abs_velocity (by grind), recoil_abs_velocity h₁,
    absRat_of_nonneg (show (0:Rat) ≤ pulse by grind)]
  rw [Rat.div_lt_iff (by grind : (0:Rat) < M₂)]
  have heq : pulse / M₁ * M₂ = pulse * M₂ / M₁ := by
    grind
  rw [heq, Rat.lt_div_iff h₁]
  have hprod := Rat.mul_lt_mul_of_pos_left h₂ hp
  grind

/-- Stronger pulse, faster recoil: recoil speed
strictly increases with pulse momentum at fixed positive mass. -/
theorem recoil_speed_mono_pulse {p₁ p₂ M : Rat}
    (h₁ : 0 ≤ p₁) (h₂ : p₁ < p₂) (hM : 0 < M) :
    absRat (recoilVelocity p₁ M) < absRat (recoilVelocity p₂ M) := by
  rw [recoil_abs_velocity hM, recoil_abs_velocity hM, absRat_of_nonneg h₁,
    absRat_of_nonneg (show (0:Rat) ≤ p₂ by grind)]
  rw [Rat.div_lt_iff hM]
  have h : p₁ / M * M = p₁ := by grind
  grind

/-- Recoil velocity determines pulse momentum and
block mass separately: from `v ≠ 0`, the mass is
`-pulse / v`. Velocity alone does not fix either;
the pair `(pulse, v)` fixes both. -/
theorem recoil_mass_recover {pulse M : Rat} (hM : M ≠ 0)
    (hv : recoilVelocity pulse M ≠ 0) :
    M = -pulse / recoilVelocity pulse M := by
  unfold recoilVelocity at *
  grind

theorem recoil_velocity_injective_pulse {M : Rat} (hM : M ≠ 0) {p₁ p₂ : Rat}
    (h : recoilVelocity p₁ M = recoilVelocity p₂ M) :
    p₁ = p₂ := by
  unfold recoilVelocity at h; grind

/-! ## The block as a rigid segment of the chain -/

/-- A rigid block of `n` sites of mass `m` each,
all moving at the recoil velocity, has segment
mass `n * m` and segment momentum exactly
`-pulse`: the chain segment and the block are the
same object, and `Momentum` bookkeeping applies to it directly. -/
theorem rigid_block_segment_momentum (pulse m : Rat)
    (a n : Nat) (hm : m ≠ 0) (hn : n ≠ 0) :
    segMass (fun _ => m) a n = (n : Rat) * m
    ∧ segMomentum (fun _ => m) (fun _ => recoilVelocity pulse ((n : Rat) * m)) a n
      = -pulse := by
  constructor
  · exact segMass_const m a n
  · rw [segMomentum_const_velocity, segMass_const]
    have hM : (n : Rat) * m ≠ 0 := by
      have hn' : (n : Rat) ≠ 0 := by
        exact_mod_cast hn
      grind
    have h := (recoil_velocity_eq pulse ((n : Rat) * m) hM).2.1
    grind

/-- More sites, gentler recoil: doubling the
number of sites in a rigid block of equal site
masses halves the recoil velocity, because it
doubles the block mass. Recoil speed falls as `1 / n` in block size. -/
theorem rigid_block_doubling_sites (pulse m : Rat) (n : Nat) (hm : m ≠ 0) (hn : n ≠ 0) :
    recoilVelocity pulse (((2 * n : Nat) : Rat) * m) = (1 / 2)
        * recoilVelocity pulse ((n : Rat) * m) := by
  have hcast : ((2 * n : Nat) : Rat) * m = 2 * ((n : Rat) * m) := by grind
  rw [hcast]
  have hM : (n : Rat) * m ≠ 0 := by
    have hn' : (n : Rat) ≠ 0 := by exact_mod_cast hn
    grind
  exact (recoil_scaling pulse ((n : Rat) * m) 1 hM)
    |>.2.2.1

/-- A pulse impulse deposited at one site of a
resting segment gives the segment exactly the
pulse momentum; if the segment then moves rigidly,
its velocity is `pulse / segMass`. Deposit and
recoil are opposite signs of the same balance. -/
theorem impulse_then_rigid_velocity (m : Nat → Rat)
    (a n j : Nat) (pulse : Rat) (hj : j < n)
    (hM : segMass m a n ≠ 0) :
    segSum (addImpulse (fun _ => 0) (a + j) pulse) a n = pulse
    ∧ segMass m a n * (pulse / segMass m a n) = pulse := by
  constructor
  · rw [segSum_addImpulse_inside _ a n j pulse hj]
    have h : segSum (fun _ => (0 : Rat)) a n = 0 := by
      rw [segSum_const]; grind
    rw [h]; grind
  · grind

end

end LeanPool.PulseRecoil
