/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.Interface

/-! # Coupled wave reflection: the specified coupled model
Candidate model only. Claims only what Lean proves.
Two half-chains meet at an interface; site `0` of each is adjacent
to it, larger sites farther away. Each site carries right-going
and left-going characteristic amplitudes (`lr`, `ll` left; `rr`,
`rl` right), pressure `p = r + l`, `Z * v = r - l`, signed flux
`(r * r - l * l) / Z`. Media differ in stiffness and mass at equal
wave speed (one site per step): `sqrt (k / m) = 1` and impedance
`Z = sqrt (k * m)` give `k = m = Z`. Declared parameters are the
positive impedances `zL`, `zR`; physical realization remains open,
and attained sign/ratio identify them against retuning.
One step shifts bulk amplitudes one site in their direction of
travel; incoming `a = lr 0`, `d = rl 0` produce outgoing
`outL zL zR a d`, `outR zL zR a d`, the unique pair matching
pressure and velocity (interface module). The one-sided
coefficients are BounceInterface's, proved equal to the attained
outgoing-to-incident ratios;
attainment exhibits a steady stream and an iterated packet.
Reuse, not duplication: the one-sided coefficient algebra is
imported from `LeanPool.BounceInterface` (`reflect`, `transmit`,
`reflectedEnergy`, `transmittedEnergy`, `rFromZRatio`); the local
names below are aliases for those definitions, and the sign, bound,
energy-fraction, and ratio facts in the interface module are derived
from BounceInterface theorems. What is new here is only the specified
two-sided coupled evolution and its attainment theorems. No
cold-front box, stack, or C19 sector claim is made, and
LatticeTransport (single chain) is not used.
Background: Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source by Joe Bolle with
Kai. Kai wrote most Lean proofs. Joe Bolle led the research, design, and review.
C19 foundation is Greg D. Partin's, credited distinctly; not
a coauthor, no C19 result used. Arithmetic is exact over `Rat`. -/

namespace LeanPool.CoupledWaveReflection

public section

/-! ## Rational helpers
Core `Rat` plus `grind` handles linear and field arithmetic once nonzero
denominators are supplied; sign facts about products and squares are supplied
explicitly, once, here.
-/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h' h'
    grind

theorem sq_eq_zero {a : Rat} (h : a * a = 0) : a = 0 := by
  cases Rat.mul_eq_zero.mp h with
  | inl h1 => exact h1
  | inr h1 => exact h1

theorem mul_nonpos_of_nonneg_of_nonpos
    {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
  grind

theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

/-- Archimedean property of `Rat`, in the form the limit
theorems need: some natural number exceeds any rational.
-/
theorem exists_nat_gt (x : Rat) : ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat)) ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat)) = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int)) = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## The coupled state -/
/-- A state of the coupled system: right-going and left-going
characteristic amplitude fields on each half-chain. Site `0` of each field is
adjacent to the interface.
-/
structure WaveState where
/-- Right-going amplitude in the left medium (toward the
interface).
-/
  lr : Nat → Rat
/-- Left-going amplitude in the left medium (away from the
interface).
-/
  ll : Nat → Rat
/-- Right-going amplitude in the right medium (away from
the interface).
-/
  rr : Nat → Rat
/-- Left-going amplitude in the right medium (toward the
interface).
-/
  rl : Nat → Rat

/-- Two states with pointwise equal fields are equal. -/
theorem WaveState.ext_fields {s t : WaveState}
    (hlr : ∀ i, s.lr i = t.lr i)
    (hll : ∀ i, s.ll i = t.ll i)
    (hrr : ∀ i, s.rr i = t.rr i)
    (hrl : ∀ i, s.rl i = t.rl i) : s = t := by
  cases s; cases t
  simp only [WaveState.mk.injEq]
  exact ⟨funext hlr, funext hll, funext hrr, funext hrl⟩

/-- The zero state: no wave anywhere. -/
@[expose] def zeroState : WaveState where
  lr := fun _ => 0
  ll := fun _ => 0
  rr := fun _ => 0
  rl := fun _ => 0

/-- Pointwise sum of states: superposition. -/
@[expose] def addState (s t : WaveState) : WaveState where
  lr := fun i => s.lr i + t.lr i
  ll := fun i => s.ll i + t.ll i
  rr := fun i => s.rr i + t.rr i
  rl := fun i => s.rl i + t.rl i

/-- Pointwise scaling of a state. -/
@[expose] def scaleState (k : Rat) (s : WaveState) : WaveState where
  lr := fun i => k * s.lr i
  ll := fun i => k * s.ll i
  rr := fun i => k * s.rr i
  rl := fun i => k * s.rl i

/-! ## Pressure, velocity, flux, energy density -/
/-- Pressure in the left medium: sum of the two amplitudes. -/
@[expose] def pressureL (s : WaveState) (i : Nat) : Rat := s.lr i + s.ll i

/-- Pressure in the right medium. -/
@[expose] def pressureR (s : WaveState) (j : Nat) : Rat := s.rr j + s.rl j

/-- Velocity in the left medium: `zL * v = lr - ll`. -/
@[expose] def velocityL (zL : Rat) (s : WaveState)
    (i : Nat) : Rat := (s.lr i - s.ll i) / zL

/-- Velocity in the right medium: `zR * v = rr - rl`. -/
@[expose] def velocityR (zR : Rat) (s : WaveState)
    (j : Nat) : Rat := (s.rr j - s.rl j) / zR

/-- Signed energy flux in the left medium, positive toward
the interface: `(lr^2 - ll^2) / zL`.
-/
@[expose] def fluxL (zL : Rat) (s : WaveState)
    (i : Nat) : Rat := (s.lr i * s.lr i - s.ll i * s.ll i) / zL

/-- Signed energy flux in the right medium, positive away
from the interface: `(rr^2 - rl^2) / zR`.
-/
@[expose] def fluxR (zR : Rat) (s : WaveState)
    (j : Nat) : Rat := (s.rr j * s.rr j - s.rl j * s.rl j) / zR

/-- Energy density at a left site. -/
@[expose] def densityL (zL : Rat) (s : WaveState)
    (i : Nat) : Rat := (s.lr i * s.lr i + s.ll i * s.ll i) / zL

/-- Energy density at a right site. -/
@[expose] def densityR (zR : Rat) (s : WaveState)
    (j : Nat) : Rat := (s.rr j * s.rr j + s.rl j * s.rl j) / zR

theorem fluxL_eq_pressure_mul_velocity
    {zL : Rat} (_hz : zL ≠ 0) (s : WaveState) (i : Nat) :
    fluxL zL s i = pressureL s i * velocityL zL s i := by
  simp only [fluxL, pressureL, velocityL]
  grind

theorem fluxR_eq_pressure_mul_velocity
    {zR : Rat} (_hz : zR ≠ 0) (s : WaveState) (j : Nat) :
    fluxR zR s j = pressureR s j * velocityR zR s j := by
  simp only [fluxR, pressureR, velocityR]
  grind

theorem densityL_nonneg {zL : Rat} (hz : 0 < zL)
    (s : WaveState) (i : Nat) : 0 ≤ densityL zL s i := by
  apply div_nonneg_of_nonneg_of_pos _ hz
  have h1 := sq_nonneg (s.lr i)
  have h2 := sq_nonneg (s.ll i)
  grind

theorem densityR_nonneg {zR : Rat} (hz : 0 < zR)
    (s : WaveState) (j : Nat) : 0 ≤ densityR zR s j := by
  apply div_nonneg_of_nonneg_of_pos _ hz
  have h1 := sq_nonneg (s.rr j)
  have h2 := sq_nonneg (s.rl j)
  grind

/-! ## Interface outgoing amplitudes and coefficients
`outL`/`outR` are the outgoing amplitudes from incoming `a` (left) and `d`
(right), defined by the closed form solving pressure/velocity matching; the
interface module proves they are the unique matching pair, so the form is a
solution of the matching law, not a postulated coefficient. -/

/-- Outgoing amplitude into the left medium. -/
@[expose] def outL (zL zR a d : Rat) : Rat :=
  ((zR - zL) * a + 2 * zL * d) / (zL + zR)

/-- Outgoing amplitude into the right medium. -/
@[expose] def outR (zL zR a d : Rat) : Rat :=
  (2 * zR * a + (zL - zR) * d) / (zL + zR)

/-- Reflection coefficient for incidence from the left. This is
exactly BounceInterface's `reflect`, imported and aliased, not a
second definition of the same algebra; the interface module proves
the outgoing amplitude is this coefficient times the incident one.
-/
@[expose] def reflCoeff (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.reflect zL zR

/-- Transmission coefficient for incidence from the left:
BounceInterface's `transmit`, aliased. -/
@[expose] def transCoeff (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.transmit zL zR

/-- Reflection coefficient for incidence from the right:
BounceInterface's `reflect` with the sides swapped. -/
@[expose] def reflCoeffR (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.reflect zR zL

/-- Transmission coefficient for incidence from the right:
BounceInterface's `transmit` with the sides swapped. -/
@[expose] def transCoeffR (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.transmit zR zL

/-- Reflected energy fraction for incidence from the left:
BounceInterface's `reflectedEnergy`, aliased. -/
@[expose] def reflFrac (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.reflectedEnergy zL zR

/-- Transmitted energy fraction for incidence from the left:
BounceInterface's `transmittedEnergy`, aliased. -/
@[expose] def transFrac (zL zR : Rat) : Rat :=
  LeanPool.BounceInterface.transmittedEnergy zL zR

/-- The alias is BounceInterface's reflection coefficient. -/
theorem reflCoeff_eq_reflect (zL zR : Rat) :
    reflCoeff zL zR = LeanPool.BounceInterface.reflect zL zR := rfl

/-- The alias is BounceInterface's transmission coefficient. -/
theorem transCoeff_eq_transmit (zL zR : Rat) :
    transCoeff zL zR = LeanPool.BounceInterface.transmit zL zR := rfl

/-- The alias is BounceInterface's reflected energy fraction. -/
theorem reflFrac_eq_reflectedEnergy (zL zR : Rat) :
    reflFrac zL zR
      = LeanPool.BounceInterface.reflectedEnergy zL zR := rfl

/-- The alias is BounceInterface's transmitted energy fraction. -/
theorem transFrac_eq_transmittedEnergy (zL zR : Rat) :
    transFrac zL zR
      = LeanPool.BounceInterface.transmittedEnergy zL zR := rfl

theorem outL_zero {zL zR : Rat} (_h : zL + zR ≠ 0) : outL zL zR 0 0 = 0 := by
  simp only [outL]; grind

theorem outR_zero {zL zR : Rat} (_h : zL + zR ≠ 0) : outR zL zR 0 0 = 0 := by
  simp only [outR]; grind

theorem outL_add {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a d a' d' : Rat) : outL zL zR (a + a') (d + d')
      = outL zL zR a d + outL zL zR a' d' := by
  simp only [outL]; grind

theorem outR_add {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a d a' d' : Rat) : outR zL zR (a + a') (d + d')
      = outR zL zR a d + outR zL zR a' d' := by
  simp only [outR]; grind

theorem outL_scale {zL zR : Rat} (_h : zL + zR ≠ 0)
    (k a d : Rat) : outL zL zR (k * a) (k * d) = k * outL zL zR a d := by
  simp only [outL]; grind

theorem outR_scale {zL zR : Rat} (_h : zL + zR ≠ 0)
    (k a d : Rat) : outR zL zR (k * a) (k * d) = k * outR zL zR a d := by
  simp only [outR]; grind

theorem outL_one_sided {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a : Rat) : outL zL zR a 0 = reflCoeff zL zR * a := by
  simp only [outL, reflCoeff, LeanPool.BounceInterface.reflect,
    LeanPool.BounceInterface.bounce]
  grind

theorem outR_one_sided {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a : Rat) : outR zL zR a 0 = transCoeff zL zR * a := by
  simp only [outR, transCoeff, LeanPool.BounceInterface.transmit]; grind

theorem outL_other_sided {zL zR : Rat} (_h : zL + zR ≠ 0)
    (d : Rat) : outL zL zR 0 d = transCoeffR zL zR * d := by
  simp only [outL, transCoeffR, LeanPool.BounceInterface.transmit]; grind

theorem outR_other_sided {zL zR : Rat} (_h : zL + zR ≠ 0)
    (d : Rat) : outR zL zR 0 d = reflCoeffR zL zR * d := by
  simp only [outR, reflCoeffR, LeanPool.BounceInterface.reflect,
    LeanPool.BounceInterface.bounce]
  grind

theorem outL_decompose {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a d : Rat) : outL zL zR a d
      = reflCoeff zL zR * a + transCoeffR zL zR * d := by
  simpa only [Rat.add_zero, Rat.zero_add, outL_one_sided _h, outL_other_sided _h] using
    outL_add _h a 0 0 d

theorem outR_decompose {zL zR : Rat} (_h : zL + zR ≠ 0)
    (a d : Rat) : outR zL zR a d
      = transCoeff zL zR * a + reflCoeffR zL zR * d := by
  simpa only [Rat.add_zero, Rat.zero_add, outR_one_sided _h, outR_other_sided _h] using
    outR_add _h a 0 0 d

theorem reflCoeffR_eq_neg {zL zR : Rat}
    (_h : zL + zR ≠ 0) : reflCoeffR zL zR = -reflCoeff zL zR :=
  LeanPool.BounceInterface.reflect_swap zL zR (by grind)

theorem transCoeff_add_reflCoeff {zL zR : Rat}
    (_h : zL + zR ≠ 0) : transCoeff zL zR = 1 + reflCoeff zL zR :=
  LeanPool.BounceInterface.transmit_eq_one_add_reflect zL zR (by grind)

/-- The interface scattering conserves energy: outgoing
energy flux density sum equals incoming, for every pair of incoming
amplitudes. This is the algebraic heart of flux conservation through the
-/
theorem scattering_energy {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    outL zL zR a d * outL zL zR a d / zL
        + outR zL zR a d * outR zL zR a d / zR = a * a / zL + d * d / zR := by
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  have h3 : zL + zR ≠ 0 := by grind
  simp only [outL, outR]
  grind

/-- Net flux through the interface from the left equals net
flux into the right: what the left medium loses at the interface, the right
medium gains.
-/
theorem scattering_flux {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    (a * a - outL zL zR a d * outL zL zR a d) / zL
      = (outR zL zR a d * outR zL zR a d - d * d) / zR := by
  have h := scattering_energy hL hR a d
  have h1 : zL ≠ 0 := by grind
  have h2 : zR ≠ 0 := by grind
  grind

/-- The scattering map is an involution: feeding the outgoing
pair back through the same interface law returns the incoming pair. This is
what makes the coupled step reversible.
-/
theorem outL_out {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    outL zL zR (outL zL zR a d) (outR zL zR a d) = a := by
  have h3 : zL + zR ≠ 0 := by grind
  simp only [outL, outR]
  grind

theorem outR_out {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) :
    outR zL zR (outL zL zR a d) (outR zL zR a d) = d := by
  have h3 : zL + zR ≠ 0 := by grind
  simp only [outL, outR]
  grind

/-! ## The coupled evolution step -/
/-- One explicit step of the coupled system. Bulk amplitudes
shift one site in their direction of travel; the interface sites receive the
outgoing amplitudes determined by the matching law from the incoming
-/
@[expose] def step (zL zR : Rat) (s : WaveState) : WaveState where
  lr := fun i => s.lr (i + 1)
  ll := fun i => match i with
    | 0 => outL zL zR (s.lr 0) (s.rl 0)
    | i + 1 => s.ll i
  rr := fun j => match j with
    | 0 => outR zL zR (s.lr 0) (s.rl 0)
    | j + 1 => s.rr j
  rl := fun j => s.rl (j + 1)

theorem step_lr (zL zR : Rat) (s : WaveState) (i : Nat) :
    (step zL zR s).lr i = s.lr (i + 1) := rfl

theorem step_rl (zL zR : Rat) (s : WaveState) (j : Nat) :
    (step zL zR s).rl j = s.rl (j + 1) := rfl

theorem step_ll_zero (zL zR : Rat) (s : WaveState) :
    (step zL zR s).ll 0 = outL zL zR (s.lr 0) (s.rl 0) := rfl

theorem step_rr_zero (zL zR : Rat) (s : WaveState) :
    (step zL zR s).rr 0 = outR zL zR (s.lr 0) (s.rl 0) := rfl

theorem step_ll_succ (zL zR : Rat) (s : WaveState)
    (i : Nat) : (step zL zR s).ll (i + 1) = s.ll i := rfl

theorem step_rr_succ (zL zR : Rat) (s : WaveState)
    (j : Nat) : (step zL zR s).rr (j + 1) = s.rr j := rfl

/-- Iterated evolution: `evolve zL zR t s` is the state
after `t` coupled steps.
-/
@[expose] def evolve (zL zR : Rat) : Nat → WaveState → WaveState
  | 0, s => s
  | t + 1, s => step zL zR (evolve zL zR t s)

theorem evolve_zero (zL zR : Rat) (s : WaveState) : evolve zL zR 0 s = s := rfl

theorem evolve_succ (zL zR : Rat) (t : Nat)
    (s : WaveState) : evolve zL zR (t + 1) s
      = step zL zR (evolve zL zR t s) := rfl

theorem evolve_one (zL zR : Rat) (s : WaveState) :
    evolve zL zR 1 s = step zL zR s := rfl

/-- Evolution composes: evolving `t + k` steps is evolving
`t` steps and then `k` more. Proved by induction on `k`.
-/
theorem evolve_add (zL zR : Rat) (s : WaveState) : ∀ t k : Nat,
      evolve zL zR (t + k) s = evolve zL zR k (evolve zL zR t s) := by
  intro t k
  induction k with
  | zero => simp [evolve_zero]
  | succ k ih =>
    have h : t + (k + 1) = (t + k) + 1 := by omega
    rw [h, evolve_succ, ih, evolve_succ]

theorem step_zeroState {zL zR : Rat}
    (h : zL + zR ≠ 0) : step zL zR zeroState = zeroState := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      simp [step_ll_zero, zeroState, outL_zero h]
    | succ i => rfl
  · cases i with
    | zero =>
      simp [step_rr_zero, zeroState, outR_zero h]
    | succ i => rfl
  · rfl

theorem step_addState {zL zR : Rat}
    (h : zL + zR ≠ 0) (s t : WaveState) : step zL zR (addState s t)
      = addState (step zL zR s) (step zL zR t) := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      simp only [step_ll_zero, addState]
      exact outL_add h _ _ _ _
    | succ i => rfl
  · cases i with
    | zero =>
      simp only [step_rr_zero, addState]
      exact outR_add h _ _ _ _
    | succ i => rfl
  · rfl

theorem step_scaleState {zL zR : Rat}
    (h : zL + zR ≠ 0) (k : Rat) (s : WaveState) : step zL zR (scaleState k s)
      = scaleState k (step zL zR s) := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      simp only [step_ll_zero, scaleState]
      exact outL_scale h k _ _
    | succ i => rfl
  · cases i with
    | zero =>
      simp only [step_rr_zero, scaleState]
      exact outR_scale h k _ _
    | succ i => rfl
  · rfl

/-- The explicit inverse step: bulk amplitudes shift back,
and the interface incoming pair is recovered from the outgoing pair by the
same scattering law, which is an involution.
-/
@[expose] def invStep (zL zR : Rat) (s : WaveState) : WaveState where
  lr := fun i => match i with
    | 0 => outL zL zR (s.ll 0) (s.rr 0)
    | i + 1 => s.lr i
  ll := fun i => s.ll (i + 1)
  rr := fun j => s.rr (j + 1)
  rl := fun j => match j with
    | 0 => outR zL zR (s.ll 0) (s.rr 0)
    | j + 1 => s.rl j

theorem invStep_lr_zero (zL zR : Rat) (s : WaveState) : (invStep zL zR s).lr 0
      = outL zL zR (s.ll 0) (s.rr 0) := rfl

theorem invStep_rl_zero (zL zR : Rat) (s : WaveState) : (invStep zL zR s).rl 0
      = outR zL zR (s.ll 0) (s.rr 0) := rfl

/-! ## Segment sums and segment energy -/
/-- Sum of `f` over sites `0, ..., n - 1`, by recursion. -/
@[expose] def segSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => segSum f n + f n

theorem segSum_succ (f : Nat → Rat) (n : Nat) :
    segSum f (n + 1) = segSum f n + f n := rfl

theorem segSum_add (f g : Nat → Rat) : ∀ n : Nat,
      segSum (fun i => f i + g i) n = segSum f n + segSum g n := by
  intro n
  induction n with
  | zero => simp only [segSum]; grind
  | succ n ih =>
    simp only [segSum_succ, ih]; grind

theorem segSum_nonneg {f : Nat → Rat}
    (hf : ∀ i, 0 ≤ f i) : ∀ n : Nat, 0 ≤ segSum f n := by
  intro n
  induction n with
  | zero => simp only [segSum]; grind
  | succ n ih =>
    rw [segSum_succ]
    have := hf n
    grind

/-- Shifting a segment sum by one site: the sum over the
shifted field is the sum over one more site minus the first term. Induction on
the segment length.
-/
theorem segSum_shift (f : Nat → Rat) : ∀ n : Nat,
      segSum (fun i => f (i + 1)) n = segSum f (n + 1) - f 0 := by
  intro n
  induction n with
  | zero => simp only [segSum]; grind
  | succ n ih =>
    have h2 : segSum f (n + 1 + 1) = segSum f (n + 1) + f (n + 1) :=
      segSum_succ f (n + 1)
    rw [segSum_succ, ih]
    grind

/-- A segment sum whose first term is replaced and whose
remaining terms are the original field shifted back.
-/
theorem segSum_cons (b : Rat) (f : Nat → Rat) : ∀ n : Nat,
      segSum (fun i => match i with
        | 0 => b
        | i + 1 => f i) (n + 1) = b + segSum f n := by
  intro n
  induction n with
  | zero => simp only [segSum]; grind
  | succ n ih =>
    have h2 : segSum f (n + 1) = segSum f n + f n := segSum_succ f n
    rw [segSum_succ, ih]
    grind

/-- Energy in the segment of `n` sites on each side of the
interface.
-/
@[expose] def segEnergy (zL zR : Rat) (s : WaveState)
    (n : Nat) : Rat := segSum (densityL zL s) n + segSum (densityR zR s) n

theorem segEnergy_nonneg {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState)
    (n : Nat) : 0 ≤ segEnergy zL zR s n := by
  simp only [segEnergy]
  have h1 := segSum_nonneg (densityL_nonneg hL s) n
  have h2 := segSum_nonneg (densityR_nonneg hR s) n
  grind

/-! ## Named states: spike, packet, steady stream -/
/-- Unit spike profile at site `a`, scaled by `A`. -/
@[expose] def deltaAt (A : Rat) (a x : Nat) : Rat := if x = a then A else 0

theorem deltaAt_ne {A : Rat} {a x : Nat} (h : x ≠ a) :
    deltaAt A a x = 0 := by simp [deltaAt, h]

/-- A single incident spike of amplitude `A` at left site
`n`, travelling toward the interface; everything else zero.
-/
@[expose] def spikeState (A : Rat) (n : Nat) : WaveState where
  lr := deltaAt A n
  ll := fun _ => 0
  rr := fun _ => 0
  rl := fun _ => 0

/-- A general incident packet: right-going profile `f` in the
left medium, everything else zero.
-/
@[expose] def packetState (f : Nat → Rat) : WaveState where
  lr := f
  ll := fun _ => 0
  rr := fun _ => 0
  rl := fun _ => 0

/-- A steady two-sided stream: constant incoming amplitudes
`a` from the left and `d` from the right, and constant outgoing amplitudes
given by the interface law. The attainment module proves this state is a fixed
-/
@[expose] def steadyState (zL zR a d : Rat) : WaveState where
  lr := fun _ => a
  ll := fun _ => outL zL zR a d
  rr := fun _ => outR zL zR a d
  rl := fun _ => d

/-- Bounded support: every field vanishes beyond site `N`. -/
@[expose] def BoundedSupport (s : WaveState) (N : Nat) : Prop :=
  ∀ i, N < i → s.lr i = 0 ∧ s.ll i = 0 ∧ s.rr i = 0 ∧ s.rl i = 0

end

end LeanPool.CoupledWaveReflection
