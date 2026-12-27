/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

public import LeanPool.SectorReadout.Fields
public import LeanPool.SectorReadout.Inversion

/-!
# Sector readout: coupled minimizers in readout coordinates

Candidate model only; declared channels as in `Basic`, coupling
`kappa` declared, not derived. A finite chain carries coupled
energy `sum f(y_i) + (kappa/2) * sum (y_{i+1} - y_i)^2`. The
question here is coordinate transport: if the same chain is read
through a sector channel, what happens to its minimizers,
stationarity, and phase-separation threshold? Answer, proved
exactly: pulling the well back through the channel inverse and
rescaling `kappa` by the inverse squared channel slope makes the
readout-coordinate energy *equal* to the density-coordinate
energy, profile by profile. Constant-profile minimizers,
strictness, uniqueness, Euler-Lagrange transfer conditions, and
the splitting threshold therefore transport with explicit
effective curvature and coupling, and their signs are unchanged.
This is not a restatement of a density-coordinate decomposition
main: the headlines are the transport identities and the
readout-coordinate minimizer/threshold statements. The main
transport, minimizer, and threshold results are in heavy-sector
coordinates: at fixed mean the constant heavy-mass profile
minimizes when both curvature and coupling are nonnegative, and
the threshold statement concerns a nonzero two-site split of a
declared quadratic well. Background only: Joe Bolle,
https://doi.org/10.5281/zenodo.25661461 (CC BY). This Lean
formalization is original work by Joe Bolle
with Kai AI assistance, released under Apache-2.0.
-/

namespace LeanPool.SectorReadout

public section

/-- Quadratic local well `(a/2) y^2 + b y + c`, curvature `a`. -/
@[expose] def quadWell (a b c y : Rat) : Rat :=
  (a / 2) * y ^ 2 + b * y + c

/-- Derivative of the quadratic well. -/
@[expose] def quadWellDeriv (a b y : Rat) : Rat := a * y + b

/-- Coupled chain energy: local sum plus `(kappa/2)` times the
interface sum. `kappa` is a declared coupling. -/
@[expose] def profileEnergy (f : Rat → Rat) (kappa : Rat)
    (ys : List Rat) : Rat :=
  profileLocal f ys + (kappa / 2) * profileCoupling ys

/-- Effective coupling in heavy-mass coordinates. -/
@[expose] def kappaA (kappa : Rat) : Rat :=
  kappa * (1000 / 511) ^ 2

/-- Effective coupling in light-mass coordinates. -/
@[expose] def kappaB (kappa : Rat) : Rat :=
  kappa * 200000000 ^ 2

/-- Effective coupling in stiffness coordinates. -/
@[expose] def kappaK (kappa : Rat) : Rat :=
  kappa * (361 / 12) ^ 2

/-- Effective curvature in heavy-mass coordinates. -/
@[expose] def curvatureA (a : Rat) : Rat :=
  a * (1000 / 511) ^ 2

/-- Well pulled back to heavy-mass coordinates. -/
@[expose] def wellA (a b c m : Rat) : Rat :=
  quadWell a b c (invA m)

/-- Well pulled back to light-mass coordinates. -/
@[expose] def wellB (a b c m : Rat) : Rat :=
  quadWell a b c (invB m)

/-- Well pulled back to stiffness coordinates. -/
@[expose] def wellK (a b c k : Rat) : Rat :=
  quadWell a b c (invK k)

/-! ## Effective parameters keep their signs -/

theorem kappaA_nonneg_iff {kappa : Rat} :
    0 ≤ kappaA kappa ↔ 0 ≤ kappa := by
  simp [kappaA]
  constructor <;> intro h <;> grind

theorem kappaA_pos_iff {kappa : Rat} :
    0 < kappaA kappa ↔ 0 < kappa := by
  simp [kappaA]
  constructor <;> intro h <;> grind

theorem kappaK_nonneg_iff {kappa : Rat} :
    0 ≤ kappaK kappa ↔ 0 ≤ kappa := by
  simp [kappaK]
  constructor <;> intro h <;> grind

theorem kappaB_nonneg_iff {kappa : Rat} :
    0 ≤ kappaB kappa ↔ 0 ≤ kappa := by
  simp [kappaB]
  constructor <;> intro h <;> grind

theorem curvatureA_nonneg_iff {a : Rat} :
    0 ≤ curvatureA a ↔ 0 ≤ a := by
  simp [curvatureA]
  constructor <;> intro h <;> grind

theorem curvatureA_pos_iff {a : Rat} :
    0 < curvatureA a ↔ 0 < a := by
  simp [curvatureA]
  constructor <;> intro h <;> grind

/-- The pulled-back heavy well is again quadratic, with
effective curvature `curvatureA a` and slope scaled by
`1000/511`. Readout coordinates do not change the well class. -/
theorem wellA_eq_quadWell (a b c m : Rat) :
    wellA a b c m
      = quadWell (curvatureA a) (b * (1000 / 511)) c m := by
  simp [wellA, quadWell, invA, curvatureA] <;> grind

theorem wellK_eq_quadWell (a b c k : Rat) :
    wellK a b c k
      = quadWell (a * (361 / 12) ^ 2) (b * (361 / 12)) c k := by
  simp [wellK, quadWell, invK] <;> grind

/-! ## Energy transport: readout energy equals density energy -/

theorem profileLocal_map_sectorA (f : Rat → Rat)
    (ys : List Rat) :
    profileLocal (fun m => f (invA m)) (ys.map sectorA)
      = profileLocal f ys := by
  induction ys with
  | nil => simp [profileLocal]
  | cons y ys ih =>
    simp [List.map_cons, profileLocal_cons, ih, invA_sectorA]

theorem profileLocal_map_sectorB (f : Rat → Rat)
    (ys : List Rat) :
    profileLocal (fun m => f (invB m)) (ys.map sectorB)
      = profileLocal f ys := by
  induction ys with
  | nil => simp [profileLocal]
  | cons y ys ih =>
    simp [List.map_cons, profileLocal_cons, ih, invB_sectorB]

theorem profileLocal_map_stiffness (f : Rat → Rat)
    (ys : List Rat) :
    profileLocal (fun k => f (invK k)) (ys.map stiffness)
      = profileLocal f ys := by
  induction ys with
  | nil => simp [profileLocal]
  | cons y ys ih =>
    simp [List.map_cons, profileLocal_cons, ih, invK_stiffness]

/-- **Energy transport, heavy channel.** With effective coupling
`kappaA kappa`, the coupled energy of the heavy-mass profile
under the pulled-back well equals the density-coordinate energy
of the original profile, for every profile. No approximation:
readout coordinates are an exact energy coordinate change. -/
theorem coupled_energy_transport_sectorA
    (a b c kappa : Rat) (ys : List Rat) :
    profileEnergy (wellA a b c) (kappaA kappa)
        (ys.map sectorA)
      = profileEnergy (quadWell a b c) kappa ys := by
  have hlocal : profileLocal (wellA a b c) (ys.map sectorA)
      = profileLocal (quadWell a b c) ys :=
    profileLocal_map_sectorA (quadWell a b c) ys
  simp [profileEnergy, hlocal, profileCoupling_map_sectorA,
    kappaA]
  grind

theorem coupled_energy_transport_sectorB
    (a b c kappa : Rat) (ys : List Rat) :
    profileEnergy (wellB a b c) (kappaB kappa)
        (ys.map sectorB)
      = profileEnergy (quadWell a b c) kappa ys := by
  have hlocal : profileLocal (wellB a b c) (ys.map sectorB)
      = profileLocal (quadWell a b c) ys :=
    profileLocal_map_sectorB (quadWell a b c) ys
  simp [profileEnergy, hlocal, profileCoupling_map_sectorB,
    kappaB]
  grind

theorem coupled_energy_transport_stiffness
    (a b c kappa : Rat) (ys : List Rat) :
    profileEnergy (wellK a b c) (kappaK kappa)
        (ys.map stiffness)
      = profileEnergy (quadWell a b c) kappa ys := by
  have hlocal : profileLocal (wellK a b c)
        (ys.map stiffness)
      = profileLocal (quadWell a b c) ys :=
    profileLocal_map_stiffness (quadWell a b c) ys
  simp [profileEnergy, hlocal, profileCoupling_map_stiffness,
    kappaK]
  grind

/-- Energy ordering is readout-invariant: one profile beats
another in density coordinates if and only if its heavy-mass
readout beats the other's, at effective coupling. Minimizers
therefore correspond exactly, not approximately. -/
theorem energy_order_transport_iff
    (a b c kappa : Rat) (ys zs : List Rat) :
    profileEnergy (quadWell a b c) kappa ys
        ≤ profileEnergy (quadWell a b c) kappa zs
      ↔ profileEnergy (wellA a b c) (kappaA kappa)
            (ys.map sectorA)
          ≤ profileEnergy (wellA a b c) (kappaA kappa)
              (zs.map sectorA) := by
  rw [coupled_energy_transport_sectorA,
    coupled_energy_transport_sectorA]

/-! ## Fixed-mean decomposition (supporting lemma) -/

theorem profileFluctSq_expand (m : Rat) (ys : List Rat) :
    profileFluctSq m ys
      = profileSq ys - 2 * m * profileTotal ys
        + ys.length * (m * m) := by
  induction ys with
  | nil =>
    simp only [profileFluctSq_nil, profileSq_nil, profileTotal_nil,
      List.length_nil]
    grind
  | cons y ys ih =>
    simp [profileFluctSq_cons, profileSq_cons,
      profileTotal_cons, ih]
    grind

theorem profileLocal_quadWell (a b c : Rat) (ys : List Rat) :
    profileLocal (quadWell a b c) ys
      = (a / 2) * profileSq ys + b * profileTotal ys
        + ys.length * c := by
  induction ys with
  | nil =>
    simp only [profileLocal_nil, profileSq_nil, profileTotal_nil,
      List.length_nil]
    grind
  | cons y ys ih =>
    simp [profileLocal_cons, profileSq_cons,
      profileTotal_cons, ih, quadWell]
    grind

/-- Fixed-mean energy decomposition in density coordinates.
Supporting lemma for the readout-coordinate minimizer below;
the headline of this module is the transport, not this split. -/
theorem coupled_decomposition_density {a b c kappa m : Rat}
    {n : Nat} {ys : List Rat}
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m) :
    profileEnergy (quadWell a b c) kappa ys
      = n * quadWell a b c m
        + (a / 2) * profileFluctSq m ys
        + (kappa / 2) * profileCoupling ys := by
  have h1 := profileLocal_quadWell a b c ys
  have h2 := profileFluctSq_expand m ys
  simp [profileEnergy, quadWell]
  rw [hlen] at h1 h2
  grind

theorem map_sectorA_replicate (n : Nat) (m : Rat) :
    (List.replicate n m).map sectorA
      = List.replicate n (sectorA m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, ih,
      List.replicate_succ]

/-! ## Constant readout profile minimizes at fixed total mass -/

/-- **Readout-coordinate minimizer.** At fixed total density
(equivalently fixed total heavy mass, by `Fields` scaling), with
both nonnegative curvature and nonnegative declared coupling,
the constant
heavy-mass profile minimizes the transported coupled energy
among heavy-mass readouts of fixed-mean density profiles. -/
theorem constant_readout_profile_minimizes
    {a b c kappa m : Rat} {n : Nat} {ys : List Rat}
    (ha : 0 ≤ a) (hk : 0 ≤ kappa)
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m) :
    profileEnergy (wellA a b c) (kappaA kappa)
        (List.replicate n (sectorA m))
      ≤ profileEnergy (wellA a b c) (kappaA kappa)
          (ys.map sectorA) := by
  rw [← map_sectorA_replicate,
    coupled_energy_transport_sectorA,
    coupled_energy_transport_sectorA,
    coupled_decomposition_density hlen htot]
  have hconst : profileEnergy (quadWell a b c) kappa
        (List.replicate n m)
      = n * quadWell a b c m := by
    simp only [profileEnergy, profileLocal_replicate,
      profileCoupling_replicate]
    grind
  rw [hconst]
  have hf := profileFluctSq_nonneg m ys
  have hc := profileCoupling_nonneg ys
  have h1 : 0 ≤ (a / 2) * profileFluctSq m ys :=
    Rat.mul_nonneg (by grind) hf
  have h2 : 0 ≤ (kappa / 2) * profileCoupling ys :=
    Rat.mul_nonneg (by grind) hc
  grind

/-- Strict version: positive declared coupling and a genuinely
non-flat profile (nonzero interface sum) make the constant
readout profile strictly better. -/
theorem constant_readout_profile_strictly_minimizes
    {a b c kappa m : Rat} {n : Nat} {ys : List Rat}
    (ha : 0 ≤ a) (hk : 0 < kappa)
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m)
    (hflat : profileCoupling ys ≠ 0) :
    profileEnergy (wellA a b c) (kappaA kappa)
        (List.replicate n (sectorA m))
      < profileEnergy (wellA a b c) (kappaA kappa)
          (ys.map sectorA) := by
  rw [← map_sectorA_replicate,
    coupled_energy_transport_sectorA,
    coupled_energy_transport_sectorA,
    coupled_decomposition_density hlen htot]
  have hconst : profileEnergy (quadWell a b c) kappa
        (List.replicate n m)
      = n * quadWell a b c m := by
    simp only [profileEnergy, profileLocal_replicate,
      profileCoupling_replicate]
    grind
  rw [hconst]
  have hf := profileFluctSq_nonneg m ys
  have hc := profileCoupling_nonneg ys
  have hcpos : 0 < profileCoupling ys := by grind
  have h1 : 0 ≤ (a / 2) * profileFluctSq m ys :=
    Rat.mul_nonneg (by grind) hf
  have h2 : 0 < (kappa / 2) * profileCoupling ys :=
    Rat.mul_pos (by grind) hcpos
  grind

theorem eq_replicate_of_fluctSq_eq_zero {m : Rat} {n : Nat}
    {ys : List Rat} (hlen : ys.length = n)
    (h : profileFluctSq m ys = 0) :
    ys = List.replicate n m := by
  induction ys generalizing n with
  | nil =>
    simp at hlen
    rw [← hlen]; simp
  | cons y ys ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      rw [profileFluctSq_cons] at h
      have hnn1 : 0 ≤ (y - m) ^ 2 := by
        have := sq_nonneg_rat (y - m); grind
      have hnn2 := profileFluctSq_nonneg m ys
      have hsq : (y - m) ^ 2 = 0 := by grind
      have hym : y = m := by
        apply Classical.byContradiction; intro hne
        have hpos : 0 < (y - m) ^ 2 := by
          have := sq_pos_rat (show y - m ≠ 0 by grind)
          grind
        grind
      have hlen' : ys.length = n := by
        simp at hlen; exact hlen
      rw [hym, ih hlen' (by grind), List.replicate_succ]

/-- Uniqueness in readout coordinates: positive curvature and
energy equality with the constant readout profile force the
density profile itself to be constant, hence its readout too. -/
theorem readout_minimizer_unique_of_pos_curvature
    {a b c kappa m : Rat} {n : Nat} {ys : List Rat}
    (ha : 0 < a) (hk : 0 ≤ kappa)
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m)
    (heq : profileEnergy (wellA a b c) (kappaA kappa)
        (ys.map sectorA)
      = profileEnergy (wellA a b c) (kappaA kappa)
          (List.replicate n (sectorA m))) :
    ys = List.replicate n m
      ∧ ys.map sectorA = List.replicate n (sectorA m) := by
  rw [← map_sectorA_replicate,
    coupled_energy_transport_sectorA,
    coupled_energy_transport_sectorA,
    coupled_decomposition_density hlen htot] at heq
  have hconst : profileEnergy (quadWell a b c) kappa
        (List.replicate n m)
      = n * quadWell a b c m := by
    simp only [profileEnergy, profileLocal_replicate,
      profileCoupling_replicate]
    grind
  rw [hconst] at heq
  have hf := profileFluctSq_nonneg m ys
  have hc := profileCoupling_nonneg ys
  have hfluct : profileFluctSq m ys = 0 := by
    apply Classical.byContradiction; intro hne
    have hfpos : 0 < profileFluctSq m ys := by grind
    have h1 : 0 < (a / 2) * profileFluctSq m ys :=
      Rat.mul_pos (by grind) hfpos
    have h2 : 0 ≤ (kappa / 2) * profileCoupling ys :=
      Rat.mul_nonneg (by grind) hc
    grind
  have hys := eq_replicate_of_fluctSq_eq_zero hlen hfluct
  exact ⟨hys, by rw [hys, map_sectorA_replicate]⟩

/-! ## Two-site splitting threshold in readout coordinates -/

theorem two_site_quad_tradeoff {a b c kappa u d : Rat} :
    profileEnergy (quadWell a b c) kappa [u + d, u - d]
      = profileEnergy (quadWell a b c) kappa [u, u]
        + (a + 2 * kappa) * d ^ 2 := by
  simp [profileEnergy, profileLocal, profileCoupling, quadWell]
  grind

/-- Splitting a constant heavy-mass pair by `delta` changes
transported energy by exactly
`(curvatureA a + 2 * kappaA kappa) * delta^2`. -/
theorem readout_splitting_tradeoff
    {a b c kappa m delta : Rat} :
    profileEnergy (wellA a b c) (kappaA kappa)
        [sectorA m + delta, sectorA m - delta]
      = profileEnergy (wellA a b c) (kappaA kappa)
          [sectorA m, sectorA m]
        + (curvatureA a + 2 * kappaA kappa) * delta ^ 2 := by
  have hwell : wellA a b c
      = quadWell (curvatureA a) (b * (1000 / 511)) c := by
    funext t; exact wellA_eq_quadWell a b c t
  rw [hwell]
  exact two_site_quad_tradeoff

theorem effective_threshold_scale (a kappa : Rat) :
    curvatureA a + 2 * kappaA kappa
      = (1000 / 511) ^ 2 * (a + 2 * kappa) := by
  simp [curvatureA, kappaA] <;> grind

/-- **Phase threshold is readout-invariant.** For a declared
quadratic well and a nonzero two-site split `delta`, splitting
the constant heavy-mass pair lowers transported energy iff
`curvatureA a + 2 * kappaA kappa < 0`, if and only if
`a + 2 * kappa < 0` in density coordinates. The exact threshold
`kappa = -a/2` transports to `kappaA kappa = -curvatureA a / 2`;
reading through the heavy channel neither creates nor removes
phase separation. -/
theorem readout_phase_threshold_iff
    {a b c kappa m delta : Rat} (hd : delta ≠ 0) :
    (profileEnergy (wellA a b c) (kappaA kappa)
        [sectorA m + delta, sectorA m - delta]
      < profileEnergy (wellA a b c) (kappaA kappa)
          [sectorA m, sectorA m]
      ↔ a + 2 * kappa < 0)
    ∧ (kappaA kappa = -curvatureA a / 2 ↔ kappa = -a / 2) := by
  have htrade := readout_splitting_tradeoff
    (a := a) (b := b) (c := c) (kappa := kappa)
    (m := m) (delta := delta)
  have hscale := effective_threshold_scale a kappa
  have hd2 : 0 < delta ^ 2 := by
    have := sq_pos_rat hd; grind
  constructor
  · rw [htrade]
    constructor
    · intro h
      have hneg : curvatureA a + 2 * kappaA kappa < 0 := by
        apply Classical.byContradiction; intro hcon
        have hnn : 0 ≤ (curvatureA a + 2 * kappaA kappa)
            * delta ^ 2 :=
          Rat.mul_nonneg (by grind) (by grind)
        grind
      rw [hscale] at hneg
      apply Classical.byContradiction; intro hcon
      have hnn : 0 ≤ (1000 / 511) ^ 2 * (a + 2 * kappa) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    · intro h
      have hneg : curvatureA a + 2 * kappaA kappa < 0 := by
        rw [hscale]
        have hpos : (0 : Rat) < (1000 / 511) ^ 2 := by grind
        have := Rat.mul_pos hpos (show (0 : Rat)
          < -(a + 2 * kappa) by grind)
        grind
      have hprod : (curvatureA a + 2 * kappaA kappa)
          * delta ^ 2 < 0 := by
        have := Rat.mul_pos (show (0 : Rat)
          < -(curvatureA a + 2 * kappaA kappa) by grind) hd2
        grind
      grind
  · simp [kappaA, curvatureA]
    constructor <;> intro h <;> grind

/-! ## Euler-Lagrange transfer condition in readout coordinates -/

theorem first_variation_eq_zero {L Q : Rat}
    (h : ∀ eps : Rat, 0 ≤ eps * L + eps ^ 2 * Q) : L = 0 := by
  apply Classical.byContradiction; intro hL
  by_cases hQ : Q + 1 = 0
  · have hpos := h (-L / (Q + 2))
    have heq : (-L / (Q + 2)) * L + (-L / (Q + 2)) ^ 2 * Q
        = -(2 * (L * L)) / ((Q + 2) * (Q + 2)) := by grind
    rw [heq] at hpos
    have hnum : 0 < 2 * (L * L) := by
      have hsq := sq_pos_rat hL; grind
    have hmul := Rat.mul_nonneg hpos (show (0 : Rat)
      ≤ (Q + 2) * (Q + 2) by
        have := sq_nonneg_rat (Q + 2); grind)
    have heq2 : (-(2 * (L * L)) / ((Q + 2) * (Q + 2)))
        * ((Q + 2) * (Q + 2)) = -(2 * (L * L)) := by grind
    rw [heq2] at hmul; grind
  · have hpos := h (-L / (Q + 1))
    have heq : (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q
        = -(L * L) / ((Q + 1) * (Q + 1)) := by grind
    rw [heq] at hpos
    have hnum : 0 < L * L := sq_pos_rat hL
    have hmul := Rat.mul_nonneg hpos (show (0 : Rat)
      ≤ (Q + 1) * (Q + 1) by
        have := sq_nonneg_rat (Q + 1); grind)
    have heq2 : (-(L * L) / ((Q + 1) * (Q + 1)))
        * ((Q + 1) * (Q + 1)) = -(L * L) := by grind
    rw [heq2] at hmul; grind

theorem three_site_transfer_energy {a b c kappa u y v eps : Rat} :
    profileEnergy (quadWell a b c) kappa [u, y + eps, v - eps]
      - profileEnergy (quadWell a b c) kappa [u, y, v]
      = eps * ((quadWellDeriv a b y - quadWellDeriv a b v)
          + kappa * (y - u) - 2 * kappa * (v - y))
        + eps ^ 2 * (a + 5 * kappa / 2) := by
  simp [profileEnergy, profileLocal, profileCoupling,
    quadWell, quadWellDeriv]
  grind

/-- Euler-Lagrange condition transported to heavy-mass
coordinates: an interior minimizer under adjacent transfer of
mass `eps` satisfies the stationarity equation with effective
curvature, scaled slope, and effective coupling. -/
theorem euler_lagrange_readout_transfer
    {a b c kappa u y v : Rat}
    (hmin : ∀ eps : Rat,
      profileEnergy (wellA a b c) (kappaA kappa) [u, y, v]
        ≤ profileEnergy (wellA a b c) (kappaA kappa)
            [u, y + eps, v - eps]) :
    (quadWellDeriv (curvatureA a) (b * (1000 / 511)) y
        - quadWellDeriv (curvatureA a) (b * (1000 / 511)) v)
      + kappaA kappa * (y - u)
      - 2 * kappaA kappa * (v - y) = 0 := by
  have hwell : wellA a b c
      = quadWell (curvatureA a) (b * (1000 / 511)) c := by
    funext t; exact wellA_eq_quadWell a b c t
  rw [hwell] at hmin
  apply first_variation_eq_zero
    (Q := curvatureA a + 5 * kappaA kappa / 2)
  intro eps
  have h := hmin eps
  have heq := three_site_transfer_energy
    (a := curvatureA a) (b := b * (1000 / 511)) (c := c)
    (kappa := kappaA kappa) (u := u) (y := y) (v := v)
    (eps := eps)
  grind

/-- Two-site stationary readout pair is flat when the effective
threshold quantity is positive: no stationary heavy-mass
interface on two sites in that regime. -/
theorem two_site_readout_minimizer_eq_of_pos
    {a b c kappa y z : Rat}
    (hpos : 0 < curvatureA a + 2 * kappaA kappa)
    (hmin : ∀ eps : Rat,
      profileEnergy (wellA a b c) (kappaA kappa) [y, z]
        ≤ profileEnergy (wellA a b c) (kappaA kappa)
            [y + eps, z - eps]) :
    y = z := by
  have hwell : wellA a b c
      = quadWell (curvatureA a) (b * (1000 / 511)) c := by
    funext t; exact wellA_eq_quadWell a b c t
  rw [hwell] at hmin
  have hL : (curvatureA a + 2 * kappaA kappa) * (y - z)
      = 0 := by
    apply first_variation_eq_zero
      (Q := curvatureA a + 2 * kappaA kappa)
    intro eps
    have h := hmin eps
    have heq : profileEnergy
          (quadWell (curvatureA a) (b * (1000 / 511)) c)
          (kappaA kappa) [y + eps, z - eps]
        - profileEnergy
          (quadWell (curvatureA a) (b * (1000 / 511)) c)
          (kappaA kappa) [y, z]
        = eps * ((curvatureA a + 2 * kappaA kappa) * (y - z))
          + eps ^ 2 * (curvatureA a + 2 * kappaA kappa) := by
      simp [profileEnergy, profileLocal, profileCoupling,
        quadWell]
      grind
    grind
  apply Classical.byContradiction; intro hne
  have hd : y - z ≠ 0 := by grind
  rcases Rat.mul_eq_zero.mp hL with h1 | h1
  · grind
  · exact hd h1

/-! ## Supporting-line wells transport too -/

theorem profileLocal_le_of_pointwise {f g : Rat → Rat}
    (h : ∀ y, g y ≤ f y) (ys : List Rat) :
    profileLocal g ys ≤ profileLocal f ys := by
  induction ys with
  | nil => simp [profileLocal]
  | cons y ys ih =>
    rw [profileLocal_cons, profileLocal_cons]
    have h1 := h y
    grind

theorem profileLocal_affine_expand (f : Rat → Rat)
    (m s : Rat) (ys : List Rat) :
    profileLocal (fun y => f m + s * (y - m)) ys
      = ys.length * f m
        + s * (profileTotal ys - ys.length * m) := by
  induction ys with
  | nil =>
    simp only [profileLocal_nil, profileTotal_nil,
      List.length_nil]
    grind
  | cons y ys ih =>
    rw [profileLocal_cons, ih, profileTotal_cons]
    simp only [List.length_cons]
    have hn : ((ys.length + 1 : Nat) : Rat)
        = ys.length + 1 := by grind
    rw [hn]
    grind

theorem profileLocal_ge_of_supporting_line {f : Rat → Rat}
    {m s : Rat} {n : Nat} {ys : List Rat}
    (hsup : ∀ y, f m + s * (y - m) ≤ f y)
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m) :
    n * f m ≤ profileLocal f ys := by
  have hsum := profileLocal_le_of_pointwise hsup ys
  rw [profileLocal_affine_expand, hlen, htot] at hsum
  have he : (n : Rat) * f m + s * ((n : Rat) * m - n * m)
      = n * f m := by grind
  rw [he] at hsum
  exact hsum

/-- General-well readout minimizer: if the density well has a
supporting line at mean `m`, the constant heavy-mass profile
minimizes transported energy at fixed mean whenever the
declared coupling is nonnegative. Quadratic wells are the
special case above; convexity at the mean is the hypothesis,
stated, not hidden. -/
theorem constant_readout_minimizes_of_supporting_line
    {f : Rat → Rat} {kappa m s : Rat}
    {n : Nat} {ys : List Rat}
    (hsup : ∀ y, f m + s * (y - m) ≤ f y)
    (hk : 0 ≤ kappa)
    (hlen : ys.length = n)
    (htot : profileTotal ys = n * m) :
    profileEnergy (fun t => f (invA t)) (kappaA kappa)
        (List.replicate n (sectorA m))
      ≤ profileEnergy (fun t => f (invA t)) (kappaA kappa)
          (ys.map sectorA) := by
  have htrans : ∀ zs : List Rat,
      profileEnergy (fun t => f (invA t)) (kappaA kappa)
          (zs.map sectorA)
        = profileEnergy f kappa zs := by
    intro zs
    simp [profileEnergy, profileLocal_map_sectorA,
      profileCoupling_map_sectorA, kappaA]
    grind
  rw [← map_sectorA_replicate, htrans, htrans]
  have hlocal := profileLocal_ge_of_supporting_line
    hsup hlen htot
  have hc := profileCoupling_nonneg ys
  have hconst : profileEnergy f kappa (List.replicate n m)
      = n * f m := by
    simp only [profileEnergy, profileLocal_replicate,
      profileCoupling_replicate]
    grind
  rw [hconst]
  simp [profileEnergy]
  have h2 : 0 ≤ (kappa / 2) * profileCoupling ys :=
    Rat.mul_nonneg (by grind) hc
  grind

end

end LeanPool.SectorReadout
