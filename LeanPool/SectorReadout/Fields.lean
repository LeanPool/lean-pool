/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

public import LeanPool.SectorReadout.Basic

/-!
# Sector readout: fields and finite chains

Candidate model only; declared channels as in `Basic`. Readout
extends from one density to profiles: site-by-site channel fields
have gradients scaled by the exact channel slopes, a channel
field is constant if and only if the density field is, and on a
finite chain the total, fluctuation sum, and interface
(coupling) sum of a channel profile are exact scalar multiples
of the density profile's. Those three scalings are what the
coupled-energy transport in `CoupledReadout` consumes. The
`0.511` calibration is declared. Background only: Joe Bolle,
https://doi.org/10.5281/zenodo.25661461 (CC BY). This Lean
formalization is original work by Joe Bolle
with Kai AI assistance, released under Apache-2.0.
-/

namespace LeanPool.SectorReadout

public section

/-! ## Field gradients read through every channel -/

theorem D_constField (c : Rat) : D (constField c) = constField 0 := by
  funext n
  simp only [D, constField]
  grind

theorem D_add (f g : Field) :
    D (fun n => f n + g n) = fun n => D f n + D g n := by
  funext n
  simp [D] <;> grind

theorem D_smul (c : Rat) (f : Field) :
    D (fun n => c * f n) = fun n => c * D f n := by
  funext n
  simp [D] <;> grind

/-- Heavy-mass gradient is `511/1000` of the density gradient,
site by site; density gradient is recovered by `1000/511`. -/
theorem D_sectorA (rho : Field) (n : Nat) :
    D (fun k => sectorA (rho k)) n
      = (511 / 1000) * D rho n := by
  simp [D, sectorA] <;> grind

theorem D_sectorB (rho : Field) (n : Nat) :
    D (fun k => sectorB (rho k)) n
      = (1 / 200000000) * D rho n := by
  simp [D, sectorB] <;> grind

theorem D_stiffness (rho : Field) (n : Nat) :
    D (fun k => stiffness (rho k)) n
      = (12 / 361) * D rho n := by
  simp [D, stiffness] <;> grind

theorem density_grad_of_sectorA (rho : Field) (n : Nat) :
    D rho n
      = (1000 / 511) * D (fun k => sectorA (rho k)) n := by
  rw [D_sectorA]; grind

theorem density_grad_of_sectorB (rho : Field) (n : Nat) :
    D rho n
      = 200000000 * D (fun k => sectorB (rho k)) n := by
  rw [D_sectorB]; grind

theorem density_grad_of_stiffness (rho : Field) (n : Nat) :
    D rho n
      = (361 / 12) * D (fun k => stiffness (rho k)) n := by
  rw [D_stiffness]; grind

/-- Gradient vanishes in a channel exactly where it vanishes in
density: flat spots are channel-independent. -/
theorem grad_zero_iff (rho : Field) (n : Nat) :
    D rho n = 0
      ↔ D (fun k => sectorA (rho k)) n = 0
        ∧ D (fun k => sectorB (rho k)) n = 0
        ∧ D (fun k => stiffness (rho k)) n = 0 := by
  rw [D_sectorA, D_sectorB, D_stiffness]
  constructor
  · intro h; rw [h]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro h; grind

/-- Sign of a gradient step is the same in every channel. -/
theorem grad_pos_iff (rho : Field) (n : Nat) :
    0 < D rho n
      ↔ 0 < D (fun k => sectorA (rho k)) n
        ∧ 0 < D (fun k => sectorB (rho k)) n
        ∧ 0 < D (fun k => stiffness (rho k)) n := by
  rw [D_sectorA, D_sectorB, D_stiffness]
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro h; grind

/-! ## Constant fields: characterization through readout -/

/-- A field with zero forward difference everywhere is constant,
proved by induction on sites. -/
theorem eq_const_of_D_eq_zero {rho : Field}
    (h : ∀ n, D rho n = 0) (n : Nat) : rho n = rho 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n
    simp [D] at hn
    grind

theorem D_eq_zero_of_const {rho : Field} {c : Rat}
    (h : ∀ n, rho n = c) (n : Nat) : D rho n = 0 := by
  simp only [D, h n, h (n + 1)]
  grind

/-- Channel field constant if and only if density field
constant, for each channel and all together. A varying density
profile cannot hide behind a constant readout in any channel. -/
theorem sectorA_field_const_iff (rho : Field) :
    (∀ i j, sectorA (rho i) = sectorA (rho j))
      ↔ ∀ i j, rho i = rho j := by
  constructor
  · intro h i j; exact sectorA_eq_iff.mp (h i j)
  · intro h i j; rw [h i j]

theorem sectorB_field_const_iff (rho : Field) :
    (∀ i j, sectorB (rho i) = sectorB (rho j))
      ↔ ∀ i j, rho i = rho j := by
  constructor
  · intro h i j; exact sectorB_eq_iff.mp (h i j)
  · intro h i j; rw [h i j]

theorem stiffness_field_const_iff (rho : Field) :
    (∀ i j, stiffness (rho i) = stiffness (rho j))
      ↔ ∀ i j, rho i = rho j := by
  constructor
  · intro h i j; exact stiffness_eq_iff.mp (h i j)
  · intro h i j; rw [h i j]

/-- No constant readout matches a varying profile: if density
differs at two sites, every channel differs there too. -/
theorem varying_profile_all_channels {rho : Field} {i j : Nat}
    (h : rho i ≠ rho j) :
    sectorA (rho i) ≠ sectorA (rho j)
      ∧ sectorB (rho i) ≠ sectorB (rho j)
      ∧ stiffness (rho i) ≠ stiffness (rho j) := by
  refine ⟨fun he => h (sectorA_eq_iff.mp he),
    fun he => h (sectorB_eq_iff.mp he),
    fun he => h (stiffness_eq_iff.mp he)⟩

/-! ## Finite chain profiles -/

/-- Total of a finite profile. -/
@[expose] def profileTotal : List Rat → Rat
  | [] => 0
  | y :: ys => y + profileTotal ys

/-- Sum of a local function over a profile. -/
@[expose] def profileLocal (f : Rat → Rat) : List Rat → Rat
  | [] => 0
  | y :: ys => f y + profileLocal f ys

/-- Interface sum of squared adjacent differences. -/
@[expose] def profileCoupling : List Rat → Rat
  | [] => 0
  | [_] => 0
  | a :: b :: ys => (b - a) ^ 2 + profileCoupling (b :: ys)

/-- Fluctuation sum of squared deviations from a center `m`. -/
@[expose] def profileFluctSq (m : Rat) : List Rat → Rat
  | [] => 0
  | y :: ys => (y - m) ^ 2 + profileFluctSq m ys

/-- Sum of squared site values. -/
@[expose] def profileSq : List Rat → Rat
  | [] => 0
  | y :: ys => y ^ 2 + profileSq ys

/-- Every adjacent pair carries equal values. -/
@[expose] def AdjacentEqual : List Rat → Prop
  | [] => True
  | [_] => True
  | a :: b :: ys => a = b ∧ AdjacentEqual (b :: ys)

theorem profileTotal_nil : profileTotal [] = 0 := by
  simp [profileTotal]

theorem profileTotal_cons (y : Rat) (ys : List Rat) :
    profileTotal (y :: ys) = y + profileTotal ys := by
  simp [profileTotal]

theorem profileLocal_nil (f : Rat → Rat) :
    profileLocal f [] = 0 := by
  simp [profileLocal]

theorem profileLocal_cons (f : Rat → Rat) (y : Rat)
    (ys : List Rat) :
    profileLocal f (y :: ys) = f y + profileLocal f ys := by
  simp [profileLocal]

theorem profileCoupling_nil : profileCoupling [] = 0 := by
  simp [profileCoupling]

theorem profileCoupling_singleton (y : Rat) :
    profileCoupling [y] = 0 := by
  simp [profileCoupling]

theorem profileCoupling_cons_cons (a b : Rat) (ys : List Rat) :
    profileCoupling (a :: b :: ys)
      = (b - a) ^ 2 + profileCoupling (b :: ys) := by
  simp [profileCoupling]

theorem profileFluctSq_nil (m : Rat) :
    profileFluctSq m [] = 0 := by
  simp [profileFluctSq]

theorem profileFluctSq_cons (m y : Rat) (ys : List Rat) :
    profileFluctSq m (y :: ys)
      = (y - m) ^ 2 + profileFluctSq m ys := by
  simp [profileFluctSq]

theorem profileSq_nil : profileSq [] = 0 := by
  simp [profileSq]

theorem profileSq_cons (y : Rat) (ys : List Rat) :
    profileSq (y :: ys) = y ^ 2 + profileSq ys := by
  simp [profileSq]

theorem profileCoupling_nonneg (ys : List Rat) :
    0 ≤ profileCoupling ys := by
  match ys with
  | [] => simp [profileCoupling]
  | [_] => simp [profileCoupling]
  | a :: b :: ys =>
    rw [profileCoupling_cons_cons]
    have h1 : 0 ≤ (b - a) ^ 2 := by
      have := sq_nonneg_rat (b - a); grind
    have h2 := profileCoupling_nonneg (b :: ys)
    grind

theorem profileFluctSq_nonneg (m : Rat) (ys : List Rat) :
    0 ≤ profileFluctSq m ys := by
  induction ys with
  | nil => simp [profileFluctSq]
  | cons y ys ih =>
    rw [profileFluctSq_cons]
    have h : 0 ≤ (y - m) ^ 2 := by
      have := sq_nonneg_rat (y - m); grind
    grind

/-- Interface sum vanishes if and only if adjacent sites are
equal throughout: no interface cost exactly for flat chains. -/
theorem profileCoupling_eq_zero_iff (ys : List Rat) :
    profileCoupling ys = 0 ↔ AdjacentEqual ys := by
  match ys with
  | [] => simp [profileCoupling, AdjacentEqual]
  | [_] => simp [profileCoupling, AdjacentEqual]
  | a :: b :: ys =>
    rw [profileCoupling_cons_cons]
    have ih := profileCoupling_eq_zero_iff (b :: ys)
    have hnn1 : 0 ≤ (b - a) ^ 2 := by
      have := sq_nonneg_rat (b - a); grind
    have hnn2 := profileCoupling_nonneg (b :: ys)
    constructor
    · intro h
      have hsq : (b - a) ^ 2 = 0 := by grind
      have hab : a = b := by
        apply Classical.byContradiction; intro hne
        have hpos : 0 < (b - a) ^ 2 := by
          have := sq_pos_rat (show b - a ≠ 0 by grind)
          grind
        grind
      exact ⟨hab, ih.mp (by grind)⟩
    · intro h
      have hab : a = b := h.1
      have hsq : (b - a) ^ 2 = 0 := by grind
      rw [hsq, ih.mpr h.2]; grind

theorem profileTotal_replicate (n : Nat) (m : Rat) :
    profileTotal (List.replicate n m) = n * m := by
  induction n with
  | zero => simp [profileTotal]
  | succ n ih =>
    rw [List.replicate_succ, profileTotal_cons, ih]
    have hn : ((n + 1 : Nat) : Rat) = n + 1 := by grind
    rw [hn]; grind

theorem profileLocal_replicate (f : Rat → Rat) (n : Nat)
    (m : Rat) :
    profileLocal f (List.replicate n m) = n * f m := by
  induction n with
  | zero => simp [profileLocal]
  | succ n ih =>
    rw [List.replicate_succ, profileLocal_cons, ih]
    have hn : ((n + 1 : Nat) : Rat) = n + 1 := by grind
    rw [hn]; grind

theorem profileCoupling_replicate (n : Nat) (m : Rat) :
    profileCoupling (List.replicate n m) = 0 := by
  match n with
  | 0 => simp [profileCoupling]
  | 1 => simp [profileCoupling]
  | n + 2 =>
    rw [List.replicate_succ, List.replicate_succ,
      profileCoupling_cons_cons]
    have ih := profileCoupling_replicate (n + 1) m
    rw [List.replicate_succ] at ih
    grind

theorem profileFluctSq_replicate (n : Nat) (m : Rat) :
    profileFluctSq m (List.replicate n m) = 0 := by
  induction n with
  | zero => simp [profileFluctSq]
  | succ n ih =>
    rw [List.replicate_succ, profileFluctSq_cons, ih]
    grind

/-! ## Chain readout scaling: totals -/

theorem profileTotal_map_sectorA (ys : List Rat) :
    profileTotal (ys.map sectorA)
      = (511 / 1000) * profileTotal ys := by
  induction ys with
  | nil => simp [profileTotal]
  | cons y ys ih =>
    simp [List.map_cons, profileTotal_cons, ih, sectorA]
    grind

theorem profileTotal_map_stiffness (ys : List Rat) :
    profileTotal (ys.map stiffness)
      = (12 / 361) * profileTotal ys := by
  induction ys with
  | nil => simp [profileTotal]
  | cons y ys ih =>
    simp [List.map_cons, profileTotal_cons, ih, stiffness]
    grind

/-- Light-mass total carries the affine offset once per site:
`n / 10000000` plus the scaled density total. -/
theorem profileTotal_map_sectorB (ys : List Rat) :
    profileTotal (ys.map sectorB)
      = ys.length / 10000000
        + (1 / 200000000) * profileTotal ys := by
  induction ys with
  | nil =>
    simp only [List.map_nil, profileTotal_nil, List.length_nil]
    grind
  | cons y ys ih =>
    simp [List.map_cons, profileTotal_cons, ih, sectorB]
    grind

/-- Equal heavy-mass totals force equal density totals: chain
mean readout is injective through any channel. -/
theorem profileTotal_eq_of_map_sectorA_eq {ys zs : List Rat}
    (h : profileTotal (ys.map sectorA)
      = profileTotal (zs.map sectorA)) :
    profileTotal ys = profileTotal zs := by
  rw [profileTotal_map_sectorA, profileTotal_map_sectorA] at h
  grind

theorem profileTotal_eq_of_map_stiffness_eq {ys zs : List Rat}
    (h : profileTotal (ys.map stiffness)
      = profileTotal (zs.map stiffness)) :
    profileTotal ys = profileTotal zs := by
  rw [profileTotal_map_stiffness,
    profileTotal_map_stiffness] at h
  grind

/-! ## Chain readout scaling: fluctuation and interface sums -/

theorem profileFluctSq_map_sectorA (m : Rat) (ys : List Rat) :
    profileFluctSq (sectorA m) (ys.map sectorA)
      = (511 / 1000) ^ 2 * profileFluctSq m ys := by
  induction ys with
  | nil => simp [profileFluctSq]
  | cons y ys ih =>
    have e1 : profileFluctSq (sectorA m) ((y :: ys).map sectorA)
        = (sectorA y - sectorA m) ^ 2
          + profileFluctSq (sectorA m) (ys.map sectorA) := by
      simp [List.map_cons, profileFluctSq_cons]
    rw [e1, profileFluctSq_cons, ih]
    simp [sectorA]
    grind

theorem profileFluctSq_map_sectorB (m : Rat) (ys : List Rat) :
    profileFluctSq (sectorB m) (ys.map sectorB)
      = (1 / 200000000) ^ 2 * profileFluctSq m ys := by
  induction ys with
  | nil => simp [profileFluctSq]
  | cons y ys ih =>
    have e1 : profileFluctSq (sectorB m) ((y :: ys).map sectorB)
        = (sectorB y - sectorB m) ^ 2
          + profileFluctSq (sectorB m) (ys.map sectorB) := by
      simp [List.map_cons, profileFluctSq_cons]
    rw [e1, profileFluctSq_cons, ih]
    simp [sectorB]
    grind

theorem profileFluctSq_map_stiffness (m : Rat)
    (ys : List Rat) :
    profileFluctSq (stiffness m) (ys.map stiffness)
      = (12 / 361) ^ 2 * profileFluctSq m ys := by
  induction ys with
  | nil => simp [profileFluctSq]
  | cons y ys ih =>
    have e1 : profileFluctSq (stiffness m) ((y :: ys).map stiffness)
        = (stiffness y - stiffness m) ^ 2
          + profileFluctSq (stiffness m) (ys.map stiffness) := by
      simp [List.map_cons, profileFluctSq_cons]
    rw [e1, profileFluctSq_cons, ih]
    simp [stiffness]
    grind

theorem profileCoupling_map_sectorA (ys : List Rat) :
    profileCoupling (ys.map sectorA)
      = (511 / 1000) ^ 2 * profileCoupling ys := by
  match ys with
  | [] => simp [profileCoupling]
  | [_] => simp [profileCoupling]
  | a :: b :: ys =>
    have ih := profileCoupling_map_sectorA (b :: ys)
    have e1 : profileCoupling ((a :: b :: ys).map sectorA)
        = (sectorA b - sectorA a) ^ 2
          + profileCoupling ((b :: ys).map sectorA) := by
      simp [List.map_cons, profileCoupling_cons_cons]
    rw [e1, profileCoupling_cons_cons, ih]
    simp [sectorA]
    grind

theorem profileCoupling_map_sectorB (ys : List Rat) :
    profileCoupling (ys.map sectorB)
      = (1 / 200000000) ^ 2 * profileCoupling ys := by
  match ys with
  | [] => simp [profileCoupling]
  | [_] => simp [profileCoupling]
  | a :: b :: ys =>
    have ih := profileCoupling_map_sectorB (b :: ys)
    have e1 : profileCoupling ((a :: b :: ys).map sectorB)
        = (sectorB b - sectorB a) ^ 2
          + profileCoupling ((b :: ys).map sectorB) := by
      simp [List.map_cons, profileCoupling_cons_cons]
    rw [e1, profileCoupling_cons_cons, ih]
    simp [sectorB]
    grind

theorem profileCoupling_map_stiffness (ys : List Rat) :
    profileCoupling (ys.map stiffness)
      = (12 / 361) ^ 2 * profileCoupling ys := by
  match ys with
  | [] => simp [profileCoupling]
  | [_] => simp [profileCoupling]
  | a :: b :: ys =>
    have ih := profileCoupling_map_stiffness (b :: ys)
    have e1 : profileCoupling ((a :: b :: ys).map stiffness)
        = (stiffness b - stiffness a) ^ 2
          + profileCoupling ((b :: ys).map stiffness) := by
      simp [List.map_cons, profileCoupling_cons_cons]
    rw [e1, profileCoupling_cons_cons, ih]
    simp [stiffness]
    grind

/-- Flatness is readout-invariant on chains: interface sum of
a channel profile vanishes if and only if the density profile
is adjacent-equal, for every channel. -/
theorem coupling_zero_readout_iff (ys : List Rat) :
    profileCoupling ys = 0
      ↔ profileCoupling (ys.map sectorA) = 0
        ∧ profileCoupling (ys.map sectorB) = 0
        ∧ profileCoupling (ys.map stiffness) = 0 := by
  rw [profileCoupling_map_sectorA, profileCoupling_map_sectorB,
    profileCoupling_map_stiffness]
  constructor
  · intro h; rw [h]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro h; grind

/-- Fluctuation vanishes in a channel exactly when it vanishes
in density: constant-profile detection is channel-independent. -/
theorem fluct_zero_readout_iff (m : Rat) (ys : List Rat) :
    profileFluctSq m ys = 0
      ↔ profileFluctSq (sectorA m) (ys.map sectorA) = 0
        ∧ profileFluctSq (sectorB m) (ys.map sectorB) = 0
        ∧ profileFluctSq (stiffness m)
            (ys.map stiffness) = 0 := by
  rw [profileFluctSq_map_sectorA, profileFluctSq_map_sectorB,
    profileFluctSq_map_stiffness]
  constructor
  · intro h; rw [h]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro h; grind

end

end LeanPool.SectorReadout
