/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Attainment

/-!
# Energy through the evolution

Candidate model only. Claims only what Lean proves.

Energy statements here are about evolved states. The
mechanical energy has an exact one-step change formula
-/

namespace LeanPool.PulseEvolution

public section

/-- Sum of squared velocity differences across existing
bonds: the bond dissipation term in the exact energy
change formula. Absent bonds contribute `0`. -/
@[expose] def bondDiffSq (p : ChainParams) (w : Nat → Rat) : Rat :=
  sumTo (fun i => if i + 1 < p.sites
    then (w (i + 1) - w i) * (w (i + 1) - w i) else 0)
    p.sites

/-- Sum of squared site forces over the chain. -/
@[expose] def forceSq (p : ChainParams) (s : ChainState) : Rat :=
  sumTo (fun i => forceAt p s i * forceAt p s i) p.sites

/-- Summation by parts on the chain: the force pairing
with any weights `w` is minus the bond pairing with
the weight differences. The boundary term vanishes
because the end bond is absent. -/
theorem sum_force_mul (p : ChainParams) (s : ChainState) (w : Nat → Rat) : sumTo (fun i =>
    forceAt p s i * w i) p.sites = -sumTo (fun i => bondAt p s i * (w (i + 1) - w i)) p.sites :=
    by
  cases hn : p.sites with
  | zero => simp [sumTo]
  | succ n =>
    have h := sumTo_by_parts (bondAt p s) w n
    have hend : bondAt p s n = 0 :=
      bondAt_of_absent (by omega)
    have hcong : sumTo (fun i => forceAt p s i * w i) (n + 1) = sumTo (fun i => (bondAt p s i -
        prevBond (bondAt p s) i) * w i) (n + 1) := by
      apply sumTo_congr
      intro i _
      rfl
    rw [hcong]
    grind

theorem stretchAt_step (p : ChainParams) (s : ChainState) (i : Nat) : stretchAt p (stepState p
    s) i = stretchAt p s i + p.dt * (if i + 1 < p.sites then (stepState p s).v (i + 1) -
    (stepState p s).v i else 0) := by
  by_cases hi : i + 1 < p.sites
  · rw [stretchAt_of_present hi, stretchAt_of_present hi,
      ite_eq_left hi]
    show (s.x (i + 1) + p.dt * stepVel p s (i + 1))
        - (s.x i + p.dt * stepVel p s i)
      = (s.x (i + 1) - s.x i)
        + p.dt * (stepVel p s (i + 1) - stepVel p s i)
    grind
  · rw [stretchAt_of_absent hi, stretchAt_of_absent hi,
      ite_eq_right hi]
    grind

theorem bondAt_step (p : ChainParams) (s : ChainState) (i : Nat) : bondAt p (stepState p s) i =
    bondAt p s i + p.stiffness * p.dt * (if i + 1 < p.sites then (stepState p s).v (i + 1) -
    (stepState p s).v i else 0) := by
  unfold bondAt
  rw [stretchAt_step]
  grind

theorem kinetic_change {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) : kinetic p
    (stepState p s) - kinetic p s = p.dt * sumTo (fun i => forceAt p s i * (stepState p s).v i)
    p.sites - (p.dt * p.dt / (2 * p.mass)) * forceSq p s := by
  have hpoint : ∀ i : Nat, (1 / 2) * p.mass * ((stepState p s).v i * (stepState p s).v i) - (1 /
      2) * p.mass * (s.v i * s.v i) = p.dt * (forceAt p s i * (stepState p s).v i) - (p.dt *
      p.dt / (2 * p.mass)) * (forceAt p s i * forceAt p s i) := by
    intro i
    show (1 / 2) * p.mass * (stepVel p s i * stepVel p s i)
        - (1 / 2) * p.mass * (s.v i * s.v i)
      = p.dt * (forceAt p s i * stepVel p s i)
        - (p.dt * p.dt / (2 * p.mass))
          * (forceAt p s i * forceAt p s i)
    unfold stepVel
    grind
  unfold kinetic forceSq
  rw [← sumTo_sub, sumTo_congr (fun i _ => hpoint i),
    sumTo_sub, sumTo_mul_left, sumTo_mul_left]

theorem potential_change (p : ChainParams) (s : ChainState) : potential p (stepState p s) -
    potential p s = -p.dt * sumTo (fun i => forceAt p s i * (stepState p s).v i) p.sites +
    (p.stiffness * p.dt * p.dt / 2) * bondDiffSq p (stepState p s).v := by
  have hpoint : ∀ i : Nat, (1 / 2) * p.stiffness * (stretchAt p (stepState p s) i * stretchAt p
      (stepState p s) i) - (1 / 2) * p.stiffness * (stretchAt p s i * stretchAt p s i) =
      p.stiffness * p.dt * (stretchAt p s i * (if i + 1 < p.sites then (stepState p s).v (i + 1)
      - (stepState p s).v i else 0)) + (p.stiffness * p.dt * p.dt / 2) * (if i + 1 < p.sites
      then ((stepState p s).v (i + 1) - (stepState p s).v i) * ((stepState p s).v (i + 1) -
      (stepState p s).v i) else 0) := by
    intro i
    rw [stretchAt_step]
    by_cases hi : i + 1 < p.sites
    · rw [ite_eq_left hi, ite_eq_left hi]; grind
    · rw [ite_eq_right hi, ite_eq_right hi,
        stretchAt_of_absent hi]; grind
  have hcross : p.stiffness * sumTo (fun i => stretchAt p s i * (if i + 1 < p.sites then
      (stepState p s).v (i + 1) - (stepState p s).v i else 0)) p.sites = sumTo (fun i => bondAt
      p s i * ((stepState p s).v (i + 1) - (stepState p s).v i)) p.sites := by
    rw [← sumTo_mul_left]
    apply sumTo_congr
    intro i _
    by_cases hi : i + 1 < p.sites
    · rw [ite_eq_left hi]
      unfold bondAt
      grind
    · rw [ite_eq_right hi, bondAt_of_absent hi,
        stretchAt_of_absent hi]
      grind
  have hparts := sum_force_mul p s (stepState p s).v
  unfold potential bondDiffSq
  rw [← sumTo_sub, sumTo_congr (fun i _ => hpoint i),
    sumTo_add, sumTo_mul_left, sumTo_mul_left]
  grind

/-- Main: exact one-step energy change. The mechanical
energy change over one evolution step is
`(dt^2 / 2) * stiffness * bondDiffSq v' - (dt^2 / (2*mass)) * forceSq`,
with `v'` the post-kick velocities. The sign is not
fixed: the formula, not a conservation claim, is the
exact statement, and it is what the modified-energy
invariant corrects. -/
theorem energy_change_exact {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) : energy p
    (stepState p s) - energy p s = (p.dt * p.dt / 2) * (p.stiffness * bondDiffSq p (stepState p
    s).v) - (p.dt * p.dt / (2 * p.mass)) * forceSq p s := by
  have hk := kinetic_change s hm
  have hp := potential_change p s
  unfold energy
  grind

theorem forceWork_change {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) : forceWork p
    (stepState p s) - forceWork p s = -p.dt * p.stiffness * bondDiffSq p (stepState p s).v +
    (p.dt / p.mass) * forceSq p s := by
  have hW' : forceWork p (stepState p s) = -sumTo (fun i => bondAt p s i * ((stepState p s).v (i
      + 1) - (stepState p s).v i)) p.sites - p.stiffness * p.dt * bondDiffSq p (stepState p s).v
      := by
    unfold forceWork
    rw [sum_force_mul p (stepState p s) (stepState p s).v]
    have hcong : sumTo (fun i => bondAt p (stepState p s) i * ((stepState p s).v (i + 1) -
        (stepState p s).v i)) p.sites = sumTo (fun i => bondAt p s i * ((stepState p s).v (i +
        1) - (stepState p s).v i) + p.stiffness * p.dt * (if i + 1 < p.sites then ((stepState p
        s).v (i + 1) - (stepState p s).v i) * ((stepState p s).v (i + 1) - (stepState p s).v i)
        else 0)) p.sites := by
      apply sumTo_congr
      intro i _
      rw [bondAt_step]
      by_cases hi : i + 1 < p.sites
      · rw [ite_eq_left hi, ite_eq_left hi]; grind
      · rw [ite_eq_right hi, ite_eq_right hi]; grind
    rw [hcong, sumTo_add, sumTo_mul_left]
    unfold bondDiffSq
    grind
  have hW : forceWork p s = sumTo (fun i => forceAt p s i * (stepState p s).v i) p.sites - (p.dt
      / p.mass) * forceSq p s := by
    unfold forceWork forceSq
    have hcong : sumTo (fun i => forceAt p s i * s.v i) p.sites = sumTo (fun i => forceAt p s i
        * (stepState p s).v i - (p.dt / p.mass) * (forceAt p s i * forceAt p s i)) p.sites := by
      apply sumTo_congr
      intro i _
      show forceAt p s i * s.v i
          = forceAt p s i * stepVel p s i
            - (p.dt / p.mass)
              * (forceAt p s i * forceAt p s i)
      unfold stepVel
      grind
    rw [hcong, sumTo_sub, sumTo_mul_left]
  have hparts := sum_force_mul p s (stepState p s).v
  grind

theorem modifiedEnergy_step {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) :
    modifiedEnergy p (stepState p s) = modifiedEnergy p s := by
  have hE := energy_change_exact s hm
  have hW := forceWork_change s hm
  unfold modifiedEnergy
  grind

/-- Main: the modified energy is conserved through the
whole evolution. For every step count `t`,
`modifiedEnergy (evolve p s t) = modifiedEnergy s`
exactly, with no stability hypothesis on `dt`. This is
the exact energy statement for the symplectic step;
the mechanical energy alone moves by the exact formula
of `energy_change_exact`. -/
theorem modified_energy_evolve_invariant {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (t
    : Nat) : modifiedEnergy p (evolve p s t) = modifiedEnergy p s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, modifiedEnergy_step _ hm, ih]

theorem energy_drift_bound {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (t : Nat) :
    absRat (energy p (evolve p s t) - energy p s) ≤ (absRat p.dt / 2) * (absRat (forceWork p s)
    + absRat (forceWork p (evolve p s t))) := by
  have hinv := modified_energy_evolve_invariant s hm t
  unfold modifiedEnergy at hinv
  have hdiff
      : energy p (evolve p s t) - energy p s = -((p.dt / 2) * (forceWork p (evolve p s t) -
      forceWork p s)) := by
    grind
  rw [hdiff, absRat_neg, absRat_mul]
  have h1 : absRat (forceWork p (evolve p s t) - forceWork p s) ≤ absRat (forceWork p (evolve p
      s t)) + absRat (forceWork p s) := by
    have h := absRat_add_le (forceWork p (evolve p s t)) (-forceWork p s)
    rw [absRat_neg] at h
    have heq : forceWork p (evolve p s t) + -forceWork p s = forceWork p (evolve p s t) -
        forceWork p s := by
      grind
    rw [heq] at h
    exact h
  have h2 : (0 : Rat) ≤ absRat (p.dt / 2) :=
    absRat_nonneg _
  have h3 : absRat (p.dt / 2) = absRat p.dt / 2 := by
    by_cases hdt : 0 ≤ p.dt
    · rw [absRat_of_nonneg hdt,
        absRat_of_nonneg (by grind)]
    · rw [absRat_of_neg (by grind),
        absRat_of_neg (by grind)]
      grind
  rw [h3]
  have h4 := Rat.mul_le_mul_of_nonneg_left h1
    (show (0 : Rat) ≤ absRat p.dt / 2 by
      have := absRat_nonneg p.dt
      grind)
  grind

theorem energy_step_le_of_dissipative {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (h :
    (p.dt * p.dt / 2) * (p.stiffness * bondDiffSq p (stepState p s).v) ≤ (p.dt * p.dt / (2 *
    p.mass)) * forceSq p s) : energy p (stepState p s) ≤ energy p s := by
  have hE := energy_change_exact s hm
  grind

theorem energy_step_ge_of_antidissipative {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0)
    (h : (p.dt * p.dt / (2 * p.mass)) * forceSq p s ≤ (p.dt * p.dt / 2) * (p.stiffness *
    bondDiffSq p (stepState p s).v)) : energy p s ≤ energy p (stepState p s) := by
  have hE := energy_change_exact s hm
  grind

/-! ## The energy floor and its attainment -/

theorem kinetic_eq_half_mass_sum (p : ChainParams) (s : ChainState) : kinetic p s = (p.mass / 2)
    * sumTo (fun i => s.v i * s.v i) p.sites := by
  unfold kinetic
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  grind

theorem comVelocity_eq_sum_div {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (hn :
    p.sites ≠ 0) : comVelocity p s = sumTo s.v p.sites / (p.sites : Rat) := by
  unfold comVelocity momentum totalMass
  have hn' : (p.sites : Rat) ≠ 0 := by exact_mod_cast hn
  grind

theorem variance_decomposition {p : ChainParams} (s : ChainState) (hm : p.mass ≠ 0) (hn :
    p.sites ≠ 0) : kinetic p s = momentum p s * momentum p s / (2 * totalMass p) + (p.mass / 2)
    * sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s)) p.sites := by
  have hn' : (p.sites : Rat) ≠ 0 := by exact_mod_cast hn
  have hc : comVelocity p s * (p.sites : Rat) = sumTo s.v p.sites := by
    rw [comVelocity_eq_sum_div s hm hn]
    grind
  have hexpand : sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s)) p.sites
      = sumTo (fun i => s.v i * s.v i) p.sites - 2 * comVelocity p s * sumTo s.v p.sites +
      (p.sites : Rat) * (comVelocity p s * comVelocity p s) := by
    have hcong : sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s)) p.sites
        = sumTo (fun i => s.v i * s.v i + (-(2 * comVelocity p s)) * s.v i + comVelocity p s *
        comVelocity p s) p.sites := by
      apply sumTo_congr
      intro i _
      grind
    rw [hcong, sumTo_add, sumTo_add, sumTo_mul_left,
      sumTo_const]
    grind
  rw [kinetic_eq_half_mass_sum, hexpand]
  unfold momentum totalMass
  grind

theorem energy_floor {p : ChainParams} (s : ChainState) (hm : 0 < p.mass) (hk : 0 ≤ p.stiffness)
    (hn : 0 < p.sites) : momentum p s * momentum p s / (2 * totalMass p) ≤ energy p s := by
  have hvar := variance_decomposition (p := p) s (by grind) (by omega)
  have hexcess : (0 : Rat)
      ≤ (p.mass / 2) * sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s))
      p.sites :=
    Rat.mul_nonneg (by grind) (sumTo_sq_nonneg _ _)
  have hpot := potential_nonneg s hk
  unfold energy
  grind

theorem energy_floor_evolve {p : ChainParams} (s : ChainState) (hm : 0 < p.mass) (hk : 0 ≤
    p.stiffness) (hn : 0 < p.sites) (t : Nat) : momentum p s * momentum p s / (2 * totalMass p)
    ≤ energy p (evolve p s t) := by
  have h := energy_floor (evolve p s t) hm hk hn
  rw [momentum_evolve_preserved] at h
  exact h

theorem potential_eq_zero_iff_flat {p : ChainParams} (s : ChainState) (hk : 0 < p.stiffness) :
    potential p s = 0 ↔ FlatOn p s := by
  constructor
  · intro hpot i hi
    have hcoef : (0 : Rat) ≤ (1 / 2) * p.stiffness := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ 1 / 2 by grind)
        (show (0 : Rat) ≤ p.stiffness by grind)
      grind
    have hterm := sumTo_eq_zero_of_nonneg
      (f := fun j => (1 / 2) * p.stiffness
        * (stretchAt p s j * stretchAt p s j))
      (fun j _ => Rat.mul_nonneg hcoef (sq_nonneg _))
      hpot i (by omega)
    have hstretch : stretchAt p s i = 0 := by
      by_cases h0 : stretchAt p s i = 0
      · exact h0
      · have hpos := sq_pos_of_ne h0
        have hk' : (0 : Rat) < (1 / 2) * p.stiffness := by
          have := Rat.mul_pos (show (0:Rat) < 1 / 2 by grind) hk
          grind
        have := Rat.mul_pos hk' hpos
        grind
    rw [stretchAt_of_present hi] at hstretch
    grind
  · intro hflat
    unfold potential
    have hcong : sumTo (fun i => (1 / 2) * p.stiffness * (stretchAt p s i * stretchAt p s i))
        p.sites = sumTo (fun _ => (0 : Rat)) p.sites := by
      apply sumTo_congr
      intro i _
      by_cases hi : i + 1 < p.sites
      · have hs : stretchAt p s i = 0 := by
          rw [stretchAt_of_present hi, hflat i hi]; grind
        rw [hs]; grind
      · rw [stretchAt_of_absent hi]; grind
    rw [hcong, sumTo_const]; grind

/-- Main: energy floor attainment, exactly. The total
energy equals the recoil floor `P^2 / (2 * M)` if and
only if every chain velocity equals the centre-of-mass
velocity and the displacement is flat: the floor is
attained precisely by rigid states, and every
non-rigid state pays a strictly positive variance or
potential excess. -/
theorem energy_floor_iff_rigid {p : ChainParams} (s : ChainState) (hm : 0 < p.mass) (hk : 0 <
    p.stiffness) (hn : 0 < p.sites) : energy p s = momentum p s * momentum p s / (2 * totalMass
    p) ↔ (∀ i : Nat, i < p.sites → s.v i = comVelocity p s) ∧ FlatOn p s := by
  have hvar := variance_decomposition (p := p) s (by grind) (by omega)
  have hexcess_nonneg : (0
      : Rat) ≤ (p.mass / 2) * sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p
      s)) p.sites :=
    Rat.mul_nonneg (by grind) (sumTo_sq_nonneg _ _)
  have hpot_nonneg := potential_nonneg (p := p) s (by grind)
  constructor
  · intro hE
    have hsum :
      (p.mass / 2) * sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s))
      p.sites + potential p s = 0 := by
      unfold energy at hE
      grind
    have hexcess : sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s))
        p.sites = 0 := by
      have h1 : (p.mass / 2) * sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity
          p s)) p.sites = 0 := by
        grind
      grind
    have hpot : potential p s = 0 := by grind
    constructor
    · intro i hi
      have h := sumTo_sq_eq_zero hexcess i hi
      grind
    · exact (potential_eq_zero_iff_flat s hk).mp hpot
  · intro h
    have hexcess : sumTo (fun i => (s.v i - comVelocity p s) * (s.v i -
          comVelocity p s)) p.sites = 0 := by
      have hcong : sumTo (fun i => (s.v i - comVelocity p s) * (s.v i - comVelocity p s))
          p.sites = sumTo (fun _ => (0 : Rat)) p.sites := by
        apply sumTo_congr
        intro i hi
        rw [h.1 i hi]; grind
      rw [hcong, sumTo_const]; grind
    have hpot : potential p s = 0 :=
      (potential_eq_zero_iff_flat s hk).mpr h.2
    unfold energy
    grind

theorem energy_of_uniform {p : ChainParams} {s : ChainState} {a V : Rat} (hx : ∀ i : Nat, s.x i
    = a) (hv : ∀ i : Nat, s.v i = V) : energy p s = (1 / 2) * totalMass p * (V * V) := by
  unfold energy kinetic potential totalMass
  have hkcong : sumTo (fun i => (1 / 2) * p.mass * (s.v i * s.v i)) p.sites = sumTo (fun _ => (1
      / 2) * p.mass * (V * V)) p.sites := by
    apply sumTo_congr
    intro i _
    rw [hv i]
  have hpcong : sumTo (fun i => (1 / 2) * p.stiffness * (stretchAt p s i * stretchAt p s i))
      p.sites = sumTo (fun _ => (0 : Rat)) p.sites := by
    apply sumTo_congr
    intro i _
    by_cases hi : i + 1 < p.sites
    · rw [stretchAt_of_present hi, hx (i + 1), hx i]; grind
    · rw [stretchAt_of_absent hi]; grind
  rw [hkcong, hpcong, sumTo_const, sumTo_const]
  grind

theorem energy_rigid_evolve {p : ChainParams} (a V : Rat) (hM : totalMass p ≠ 0) (t : Nat) :
    energy p (evolve p (rigidState a V) t) = (1 / 2) * totalMass p * (V * V) := by
  have h := (rigid_exact_evolution a V hM t).1
  apply energy_of_uniform (a := a + (t : Rat) * p.dt * V)
    (V := V)
  · intro i; exact (h i).1
  · intro i; exact (h i).2

theorem kinetic_scale (p : ChainParams) (c : Rat) (s : ChainState) : kinetic p (scaleState c s)
    = (c * c) * kinetic p s := by
  unfold kinetic
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  show (1 / 2) * p.mass * ((c * s.v i) * (c * s.v i))
      = (c * c) * ((1 / 2) * p.mass * (s.v i * s.v i))
  grind

theorem potential_scale (p : ChainParams) (c : Rat) (s : ChainState) : potential p (scaleState c
    s) = (c * c) * potential p s := by
  unfold potential
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  have hs : stretchAt p (scaleState c s) i = c * stretchAt p s i := by
    unfold stretchAt scaleState
    split <;> grind
  rw [hs]; grind

theorem energy_scale (p : ChainParams) (c : Rat) (s : ChainState) : energy p (scaleState c s) =
    (c * c) * energy p s := by
  unfold energy
  rw [kinetic_scale, potential_scale]; grind

theorem forceWork_scale (p : ChainParams) (c : Rat) (s : ChainState) : forceWork p (scaleState c
    s) = (c * c) * forceWork p s := by
  unfold forceWork
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro i _
  rw [forceAt_scale]
  show (c * forceAt p s i) * (c * s.v i)
      = (c * c) * (forceAt p s i * s.v i)
  grind

theorem stepState_dt_zero {p : ChainParams} (hdt : p.dt = 0) (s : ChainState) (i : Nat) :
    (stepState p s).x i = s.x i ∧ (stepState p s).v i = s.v i := by
  constructor
  · show s.x i + p.dt * stepVel p s i = s.x i
    rw [hdt]; grind
  · show stepVel p s i = s.v i
    unfold stepVel
    rw [hdt]; grind

end

end LeanPool.PulseEvolution
