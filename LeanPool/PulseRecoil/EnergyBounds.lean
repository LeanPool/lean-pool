/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseRecoil.Recoil

/-!
# Energy-momentum bounds for a finite segment
 Candidate model only. Claims only what Lean proves.
 Momentum alone does not fix kinetic energy: a
segment carrying total momentum `P` with total
mass `M` can waste arbitrary energy in internal
motion, but it cannot go below `P^2 / (2 * M)`.
That floor is the recoil energy of `Recoil`, and
it is attained exactly by rigid motion. This
module proves the finite-sum Cauchy bound behind
it, `(sum m v)^2 ≤ (sum m) (sum m v^2)`, by
induction on segment length through the exact shift identity
`sum m (v - x)^2 = sum m v^2 - 2 x P + x^2 M`,
then the kinetic-energy floor, the exact excess-energy decomposition around the
centre-of-mass velocity, equality for uniform
velocity, strictness for two sites moving
differently, and the potential-energy side of the
chain. No square roots appear; every bound is stated squared, exactly over `Rat`.
 Overlap fence: energy-momentum bounds for a
specified chain segment, not a reflection law and
not a mode spectrum. Background and credits are in `Basic`: main paper Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source; C19 foundation Greg D.
Partin (c19-core), credited distinctly, not a
coauthor, no derivation from C19 claimed.
-/

namespace LeanPool.PulseRecoil

public section

/-! ## The shift identity and weighted squares -/

/-- Weighted square sum of velocities:
`sum m i * (v i)^2` over the segment. Twice the
kinetic energy, kept unhalved for the algebra. -/
@[expose] def segWeightedSq (m v : Nat → Rat) (a n : Nat) : Rat :=
  segSum (fun i => m i * (v i * v i)) a n

theorem segKinetic_eq_half_weightedSq (m v : Nat → Rat) (a n : Nat) : segKinetic m v a n
      = (1 / 2) * segWeightedSq m v a n := by
  unfold segKinetic segWeightedSq
  rw [← segSum_const_mul]
  apply segSum_congr
  intro i; grind

/-- The shift identity, by induction on segment
length: shifting every velocity by `x` changes the weighted square sum by exactly
`-2 * x * P + x^2 * M`. This one identity is the
whole Cauchy bound and the whole excess-energy
decomposition; both are read off it at `x = P / M`. -/
theorem segWeightedSq_shift (m v : Nat → Rat) (x : Rat) (a n : Nat) :
    segSum (fun i => m i * ((v i - x) * (v i - x))) a n = segWeightedSq m v a n
        - 2 * x * segMomentum m v a n
        + x * x * segMass m a n := by
  induction n with
  | zero =>
    show (0 : Rat) = segWeightedSq m v a 0 - 2 * x * segMomentum m v a 0
      + x * x * segMass m a 0
    unfold segWeightedSq segMomentum segMass
    show (0 : Rat) = 0 - 2 * x * 0 + x * x * 0
    grind
  | succ n ih =>
    show segSum (fun i => m i * ((v i - x) * (v i - x))) a n
        + m (a + n) * ((v (a + n) - x) * (v (a + n) - x))
      = segWeightedSq m v a (n + 1) - 2 * x * segMomentum m v a (n + 1)
        + x * x * segMass m a (n + 1)
    unfold segWeightedSq segMomentum segMass at *
    show segSum (fun i => m i * ((v i - x) * (v i - x))) a n
        + m (a + n) * ((v (a + n) - x) * (v (a + n) - x))
      = (segSum (fun i => m i * (v i * v i)) a n + m (a + n) * (v (a + n) * v (a + n)))
        - 2 * x * (segSum (siteMomentum m v) a n + siteMomentum m v (a + n))
        + x * x * (segSum m a n + m (a + n))
    rw [ih]
    unfold siteMomentum
    grind

theorem segWeightedSq_nonneg {m v : Nat → Rat} (a n : Nat) (h : ∀ i, 0 ≤ m i) :
    0 ≤ segWeightedSq m v a n := by
  unfold segWeightedSq
  apply segSum_nonneg
  intro i
  exact Rat.mul_nonneg (h i) (sq_nonneg (v i))

theorem segShiftSq_nonneg {m v : Nat → Rat} (x : Rat) (a n : Nat) (h : ∀ i, 0 ≤ m i) :
    0 ≤ segSum (fun i => m i * ((v i - x) * (v i - x))) a n := by
  apply segSum_nonneg
  intro i
  exact Rat.mul_nonneg (h i) (sq_nonneg (v i - x))

theorem segKinetic_nonneg {m v : Nat → Rat} (a n : Nat) (h : ∀ i, 0 ≤ m i) :
    0 ≤ segKinetic m v a n := by
  rw [segKinetic_eq_half_weightedSq]
  have hnn : 0 ≤ segWeightedSq m v a n :=
    segWeightedSq_nonneg a n h
  grind

/-! ## The Cauchy energy-momentum bound -/

/-- Main: finite-sum Cauchy bound for a chain
segment, proved by induction through the shift
identity. For nonnegative site masses, `(total momentum)^2 ≤ (total mass) *
(sum m v^2)`. The zero-mass case is handled
honestly: nonnegative masses summing to zero are
each zero on the segment, so the momentum is zero
too. No square root, no limit, no analysis: a finite rational inequality. -/
theorem weighted_cauchy_momentum (m v : Nat → Rat) (a n : Nat) (hm : ∀ i, 0 ≤ m i) :
    segMomentum m v a n * segMomentum m v a n
      ≤ segMass m a n * segWeightedSq m v a n := by
  by_cases hM : segMass m a n = 0
  · have hzero : ∀ j, j < n → m (a + j) = 0 :=
      segSum_eq_zero_of_nonneg a n hm hM
    have hP : segMomentum m v a n = 0 := by
      unfold segMomentum
      have h : segSum (siteMomentum m v) a n = segSum (fun _ => 0) a n := by
        apply segSum_congr_mem
        intro j hj
        unfold siteMomentum
        rw [hzero j hj]; grind
      rw [h, segSum_const]; grind
    rw [hP, hM]; grind
  · have hMpos : 0 < segMass m a n := by
      have hnonneg := segMass_nonneg a n hm
      grind
    have hshift := segShiftSq_nonneg (m := m) (v := v)
      (segMomentum m v a n / segMass m a n) a n hm
    rw [segWeightedSq_shift] at hshift
    have hkey : segMomentum m v a n * segMomentum m v a n / segMass m a n
        ≤ segWeightedSq m v a n := by
      have heq : 2 * (segMomentum m v a n / segMass m a n) * segMomentum m v a n
            - (segMomentum m v a n / segMass m a n)
              * (segMomentum m v a n / segMass m a n)
              * segMass m a n
          = segMomentum m v a n * segMomentum m v a n / segMass m a n := by
        grind
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_right hkey
      (show (0:Rat) ≤ segMass m a n by grind)
    have heq2 : segMomentum m v a n * segMomentum m v a n / segMass m a n
          * segMass m a n
        = segMomentum m v a n * segMomentum m v a n := by grind
    rw [heq2] at hmul
    grind

/-- Main: the kinetic-energy floor. A segment of
positive total mass `M` carrying momentum `P` has
kinetic energy at least `P^2 / (2 * M)`, the
recoil energy of a rigid block with that momentum.
Internal motion only adds energy; it cannot subsidise the momentum. -/
theorem kinetic_energy_lower_bound (m v : Nat → Rat) (a n : Nat) (hm : ∀ i, 0 ≤ m i)
    (hM : 0 < segMass m a n) :
    segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
      ≤ segKinetic m v a n := by
  have hcauchy := weighted_cauchy_momentum m v a n hm
  rw [segKinetic_eq_half_weightedSq]
  rw [div_le_iff_of_pos (by grind : (0:Rat) < 2 * segMass m a n)]
  grind

/-- The floor in recoil form: kinetic energy of
any segment motion carrying momentum `-pulse` is
at least the rigid recoil energy. Rigid recoil is
the cheapest way to carry the momentum the pulse demands. -/
theorem kinetic_energy_ge_recoil {m v : Nat → Rat}
    {a n : Nat} {pulse : Rat} (hm : ∀ i, 0 ≤ m i)
    (hM : 0 < segMass m a n)
    (hP : segMomentum m v a n = -pulse) :
    recoilEnergy pulse (segMass m a n) ≤ segKinetic m v a n := by
  have h := kinetic_energy_lower_bound m v a n hm hM
  unfold recoilEnergy
  rw [hP] at h
  grind

/-! ## Excess energy decomposition -/

/-- Main: exact excess-energy decomposition.
Segment kinetic energy is the centre-of-mass
floor `P^2 / (2 * M)` plus exactly half the
mass-weighted squared deviation of site velocities
from the centre-of-mass velocity `P / M`. The
excess is a sum of squares, hence nonnegative, and
it is the precise energy cost of non-rigid motion. -/
theorem energy_excess_decomposition (m v : Nat → Rat)
    (a n : Nat) (hM : segMass m a n ≠ 0) :
    segKinetic m v a n = segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
        + (1 / 2) * segSum (fun i => m i * ((v i - segVelocity m v a n)
                * (v i - segVelocity m v a n))) a n := by
  have hshift := segWeightedSq_shift m v (segVelocity m v a n) a n
  unfold segVelocity at hshift ⊢
  rw [segKinetic_eq_half_weightedSq]
  grind

/-- The excess vanishes term by term or not at
all: kinetic energy equals the floor iff every site with positive mass moves at the
centre-of-mass velocity. Equality in the energy
bound is rigid motion, characterised exactly. -/
theorem kinetic_eq_floor_iff_rigid {m v : Nat → Rat} {a n : Nat} (hm : ∀ i, 0 ≤ m i)
    (hM : segMass m a n ≠ 0) :
    segKinetic m v a n = segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
      ↔ ∀ j, j < n → m (a + j) * ((v (a + j) - segVelocity m v a n)
              * (v (a + j) - segVelocity m v a n))
            = 0 := by
  rw [energy_excess_decomposition m v a n hM]
  constructor
  · intro h
    have hexcess : segSum (fun i => m i * ((v i - segVelocity m v a n)
            * (v i - segVelocity m v a n))) a n = 0 := by
      grind
    exact segSum_eq_zero_of_nonneg a n (fun i => Rat.mul_nonneg (hm i)
        (sq_nonneg _)) hexcess
  · intro h
    have hexcess : segSum (fun i => m i * ((v i - segVelocity m v a n)
            * (v i - segVelocity m v a n))) a n = 0 := by
      have hcong : segSum (fun i => m i * ((v i - segVelocity m v a n)
              * (v i - segVelocity m v a n))) a n
          = segSum (fun _ => 0) a n :=
        segSum_congr_mem a n h
      rw [hcong, segSum_const]; grind
    rw [hexcess]; grind

/-! ## Equality for uniform velocity, strictness -/

/-- Main: uniform velocity attains the floor.
If every site moves at velocity `V`, segment momentum is `M * V`, kinetic energy is
`(1/2) * M * V^2`, and that equals `P^2 / (2 * M)`
when `M ≠ 0`. Rigid motion is exactly the minimiser the decomposition promises. -/
theorem uniform_velocity_equality (m : Nat → Rat)
    (V : Rat) (a n : Nat) (hM : segMass m a n ≠ 0) :
    segMomentum m (fun _ => V) a n = segMass m a n * V
    ∧ segKinetic m (fun _ => V) a n = (1 / 2) * segMass m a n * (V * V)
    ∧ segKinetic m (fun _ => V) a n = segMomentum m (fun _ => V) a n
          * segMomentum m (fun _ => V) a n
          / (2 * segMass m a n) := by
  refine ⟨segMomentum_const_velocity m V a n, ?_, ?_⟩
  · rw [segKinetic_eq_half_weightedSq]
    unfold segWeightedSq segMass
    rw [← segSum_const_mul]
    have hcong : segSum (fun i => (1/2) * (m i * (V * V))) a n
        = segSum (fun i => ((1/2) * (V * V)) * m i) a n := by
      apply segSum_congr
      intro i; grind
    rw [hcong, segSum_const_mul]; grind
  · rw [segMomentum_const_velocity]
    have hKE : segKinetic m (fun _ => V) a n = (1 / 2) * segMass m a n * (V * V) := by
      rw [segKinetic_eq_half_weightedSq]
      unfold segWeightedSq segMass
      rw [← segSum_const_mul]
      have hcong : segSum (fun i => (1/2) * (m i * (V * V))) a n
            = segSum (fun i => ((1/2) * (V * V)) * m i) a n := by
        apply segSum_congr
        intro i; grind
      rw [hcong, segSum_const_mul]; grind
    rw [hKE]; grind

/-- Two sites moving at different velocities pay
strictly more than the floor: the Cauchy gap for two positive masses is exactly
`m₁ * m₂ * (v₁ - v₂)^2`, strictly positive when
the velocities differ. Internal relative motion is never free. -/
theorem two_site_cauchy_gap (m₁ m₂ v₁ v₂ : Rat) :
    (m₁ + m₂) * (m₁ * (v₁ * v₁) + m₂ * (v₂ * v₂))
        - (m₁ * v₁ + m₂ * v₂) * (m₁ * v₁ + m₂ * v₂)
      = m₁ * m₂ * ((v₁ - v₂) * (v₁ - v₂)) := by
  grind

theorem two_site_cauchy_strict {m₁ m₂ v₁ v₂ : Rat}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hv : v₁ ≠ v₂) :
    (m₁ * v₁ + m₂ * v₂) * (m₁ * v₁ + m₂ * v₂) < (m₁ + m₂)
        * (m₁ * (v₁ * v₁) + m₂ * (v₂ * v₂)) := by
  have hgap := two_site_cauchy_gap m₁ m₂ v₁ v₂
  have hpos : 0 < m₁ * m₂ * ((v₁ - v₂) * (v₁ - v₂)) := by
    apply Rat.mul_pos (Rat.mul_pos hm₁ hm₂)
    apply sq_pos_of_ne
    grind
  grind

/-! ## Potential energy and total energy -/

theorem segPotential_nonneg {k : Rat} {u : Nat → Rat} (a n : Nat) (hk : 0 ≤ k) :
    0 ≤ segPotential k u a n := by
  unfold segPotential
  apply segSum_nonneg
  intro i
  have h1 : (0:Rat) ≤ (1/2) * k := by grind
  exact Rat.mul_nonneg h1 (sq_nonneg _)

theorem segPotential_const_displacement (k c : Rat) (a n : Nat) :
    segPotential k (fun _ => c) a n = 0 := by
  unfold segPotential
  have hcong : segSum (fun i => (1/2) * k * (stretch (fun _ => c) i
          * stretch (fun _ => c) i)) a n
      = segSum (fun _ => 0) a n := by
    apply segSum_congr
    intro i
    rw [stretch_const]; grind
  rw [hcong, segSum_const]; grind

/-- Bond tension squared is twice stiffness times
bond potential density: `(bond i)^2 = 2 * k *
((1/2) * k * stretch^2)` when written out. Large
end tension, the only momentum leak channel, is
large stored potential energy at the end bond. -/
theorem bond_sq_eq_two_k_potential (k : Rat) (u : Nat → Rat) (i : Nat) :
    bond k u i * bond k u i = 2 * k * ((1 / 2) * k * (stretch u i * stretch u i)) := by
  unfold bond; grind

/-- Total segment energy, kinetic plus potential,
is at least the momentum floor: potential energy
cannot subsidise momentum either. -/
theorem total_energy_lower_bound {m v : Nat → Rat} {k : Rat} {u : Nat → Rat} {a n : Nat}
    (hm : ∀ i, 0 ≤ m i) (hk : 0 ≤ k)
    (hM : 0 < segMass m a n) :
    segMomentum m v a n * segMomentum m v a n / (2 * segMass m a n)
      ≤ segKinetic m v a n + segPotential k u a n := by
  have hfloor := kinetic_energy_lower_bound m v a n hm hM
  have hpot := segPotential_nonneg (k := k) (u := u) a n hk
  grind

theorem segKinetic_split (m v : Nat → Rat) (a n m' : Nat) : segKinetic m v a (n + m')
      = segKinetic m v a n + segKinetic m v (a + n) m' := by
  unfold segKinetic
  rw [segSum_split]

theorem segMomentum_split (m v : Nat → Rat) (a n m' : Nat) : segMomentum m v a (n + m')
      = segMomentum m v a n + segMomentum m v (a + n) m' := by
  unfold segMomentum
  rw [segSum_split]

/-! ## Impulse energy cost at one site -/

/-- Energy cost of an impulse: changing one site's
velocity by `J / m` changes its kinetic energy by
exactly `v * J + J^2 / (2 * m)`. From rest the
cost is the recoil form `J^2 / (2 * m)`; moving
with the impulse costs more, against it less, by exactly `v * J`. -/
theorem impulse_energy_cost (m v J : Rat) (hm : m ≠ 0) :
    (1 / 2) * m * ((v + J / m) * (v + J / m)) - (1 / 2) * m * (v * v)
      = v * J + J * J / (2 * m)
    ∧ (v = 0 → (1 / 2) * m * ((v + J / m) * (v + J / m)) = recoilEnergy J m) := by
  unfold recoilEnergy
  constructor
  · grind
  · intro hv; rw [hv]; grind

/-- Absolute momentum bound, squared form:
`|P|^2 ≤ 2 * M * KE`. The floor restated without division, for threshold use. -/
theorem abs_momentum_sq_le {m v : Nat → Rat} {a n : Nat} (hm : ∀ i, 0 ≤ m i) :
    absRat (segMomentum m v a n) * absRat (segMomentum m v a n)
      ≤ 2 * segMass m a n * segKinetic m v a n := by
  have hcauchy := weighted_cauchy_momentum m v a n hm
  rw [absRat_sq, segKinetic_eq_half_weightedSq]
  grind

end

end LeanPool.PulseRecoil
