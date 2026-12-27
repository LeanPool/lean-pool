/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.GravityHesitanceAtmosphere.Attainment
public import LeanPool.GravityHesitanceAtmosphere.Basic
public import LeanPool.GravityHesitanceAtmosphere.Coupled
public import LeanPool.GravityHesitanceAtmosphere.Evolution
public import LeanPool.GravityHesitanceAtmosphere.Falsification
public import LeanPool.GravityHesitanceAtmosphere.Regimes

/-! # Gravity hesitance and atmosphere exercises -/

open LeanPool.GravityHesitanceAtmosphere

challenge_pair

public theorem scale_height_jeans_escape_relations_challenge :
    ∀ {G M m T R : Rat} (_ : 0 < G) (_ : 0 < M) (_ : 0 < m) (_ : 0 < T) (_ : 0 < R),
      jeansParam G M m T R
        = R / scaleHeight T m (surfaceGravity G M R)
      ∧ escapeSq G M R
        = 2 * surfaceGravity G M R * R
      ∧ jeansParam G M m T R
        = escapeSq G M R / (2 * thermalSq T m)
      ∧ 0 < scaleHeight T m (surfaceGravity G M R) := scale_height_jeans_escape_relations

public theorem hesitance_mass_difference_challenge :
    ∀ {H sigma M : Rat} (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 < M),
      massIn H sigma M = yStar H sigma * M
      ∧ massDiff H sigma M = delta H sigma * M
      ∧ massDiff H sigma M / massIn H sigma M
        = sigma / H
      ∧ sigma = H * delta H sigma
          / (1 - delta H sigma)
      ∧ (massIn H sigma M < M ↔ 0 < sigma)
      ∧ effHeight H sigma = H / yStar H sigma := hesitance_mass_difference

public theorem gravity_relaxation_evolution_challenge :
    ∀ {H sigma y0 y1 y2 : Rat} (_ : 0 < H) (_ : 0 ≤ sigma) (t : Nat),
      stepY H sigma (yStar H sigma) = yStar H sigma
      ∧ evolveY H sigma y0 t
        = yStar H sigma + powR (delta H sigma) t
          * (y0 - yStar H sigma)
      ∧ evolveY H sigma y1 t - evolveY H sigma y2 t
        = powR (delta H sigma) t * (y1 - y2)
      ∧ absR (evolveY H sigma y0 t - yStar H sigma)
        = powR (delta H sigma) t
          * absR (y0 - yStar H sigma)
      ∧ absR (evolveY H sigma y0 t - yStar H sigma)
        ≤ absR (y0 - yStar H sigma) := gravity_relaxation_evolution

public theorem atmosphere_column_evolution_challenge :
    ∀ {H sigma e0 s c0 : Rat} (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 < e0) (_ : e0 ≤ 1)
      (_ : 0 ≤ s) (_ : 0 ≤ c0) (t : Nat),
      stepC H sigma e0 s (columnStar H sigma e0 s)
        = columnStar H sigma e0 s
      ∧ columnStar H sigma e0 s
        = s / e0 * (1 + sigma / H)
      ∧ evolveC H sigma e0 s c0 t
        = columnStar H sigma e0 s
          + powR (retention H sigma e0) t
            * (c0 - columnStar H sigma e0 s)
      ∧ 0 ≤ evolveC H sigma e0 s c0 t
      ∧ evolveC H sigma e0 s c0 t
          + sumR (fun k => escapeFrac H sigma e0
              * evolveC H sigma e0 s c0 k) t
        = c0 + t * s := atmosphere_column_evolution

public theorem gravity_attainment_and_obstruction_challenge :
    ∀ {H sigma y0 eps : Rat} (_ : 0 < H) (_ : 0 < sigma) (_ : 0 < eps) {t : Nat} (_ : 0 < t),
      (evolveY H sigma y0 t = yStar H sigma
        ↔ y0 = yStar H sigma)
      ∧ (∃ n : Nat,
          absR (evolveY H sigma y0 n - yStar H sigma)
            < eps)
      ∧ evolveY H 0 y0 t = yStar H 0
      ∧ (∀ target : Rat, ∃ drive : Rat,
          (sigma * y0 + H * drive) / (H + sigma)
            = target) := gravity_attainment_and_obstruction

public theorem atmosphere_attainment_challenge :
    ∀ {H sigma e0 s c0 eps : Rat} (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 < e0) (_ : e0 ≤ 1)
      (_ : 0 < retention H sigma e0) (_ : 0 < eps) {t : Nat},
      (evolveC H sigma e0 s c0 t
        = columnStar H sigma e0 s
      ↔ c0 = columnStar H sigma e0 s)
      ∧ (∃ n : Nat,
          absR (evolveC H sigma e0 s c0 n
            - columnStar H sigma e0 s) < eps)
      ∧ (∀ target : Rat, ∃ src : Rat,
          stepC H sigma e0 src c0 = target
            ∧ ∀ src' : Rat,
              stepC H sigma e0 src' c0 = target
                → src' = src) := atmosphere_attainment

public theorem retention_comparison_challenge :
    ∀ {H s1 s2 e0 s c0 : Rat} (_ : 0 < H) (_ : 0 ≤ s1) (_ : s1 < s2) (_ : 0 < e0)
      (_ : e0 ≤ 1) (_ : 0 < s) (_ : 0 < c0) {t : Nat} (_ : 0 < t),
      escapeFrac H s2 e0 < escapeFrac H s1 e0
      ∧ retention H s1 e0 < retention H s2 e0
      ∧ columnStar H s1 e0 s < columnStar H s2 e0 s
      ∧ evolveC H s1 e0 0 c0 t
        < evolveC H s2 e0 0 c0 t := retention_comparison

public theorem layer_profile_column_challenge :
    ∀ {H sigma rho0 : Rat} (_ : 0 < H) (_ : 0 < sigma) (_ : 0 ≤ rho0) (n : Nat),
      sumR (layerDensity H sigma rho0) n
        = rho0 * (effHeight H sigma / sigma)
          * (1 - powR (yStar H sigma) n)
      ∧ sumR (layerDensity H sigma rho0) n
        ≤ rho0 * (effHeight H sigma / sigma)
      ∧ (∀ k : Nat, 0 ≤ layerDensity H sigma rho0 k) := layer_profile_column

public theorem light_bounce_attenuation_challenge :
    ∀ {z1 z2 k sigma : Rat} (_ : 0 < z1) (_ : 0 < z2) (_ : 0 < k) (_ : 0 < sigma)
      (_ : z1 ≠ z2),
      lightBounce z1 z2 k sigma
        = LeanPool.BounceInterface.rEff (z2 / z1)
            (k * sigma)
      ∧ lightBounce z1 z2 k 0
        = LeanPool.BounceInterface.reflect z1 z2
      ∧ (0 < lightBounce z1 z2 k sigma ↔ z1 < z2)
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ lightBounce z1 z2 k sigma
          * lightBounce z1 z2 k sigma
        + LeanPool.BounceInterface.diffuse (z2 / z1)
            (k * sigma)
        = LeanPool.BounceInterface.rSharp (z2 / z1)
          * LeanPool.BounceInterface.rSharp (z2 / z1) := light_bounce_attenuation

public theorem light_bounce_identifies_sigma_challenge :
    ∀ {z1 z2 k s1 s2 : Rat} (_ : 0 < z1) (_ : 0 < z2) (_ : 0 < k)
      (_ : 0 ≤ s1) (_ : 0 ≤ s2) (_ : z1 < z2),
      s1 = (LeanPool.BounceInterface.reflect z1 z2
        / lightBounce z1 z2 k s1 - 1) / k
      ∧ (lightBounce z1 z2 k s1
          = lightBounce z1 z2 k s2 → s1 = s2)
      ∧ (s1 < s2
          → lightBounce z1 z2 k s2
            < lightBounce z1 z2 k s1) := light_bounce_identifies_sigma

public theorem two_wavenumber_identification_challenge :
    ∀ {z1 z2 k1 k2 sigma : Rat} (_ : 0 < z1) (_ : 0 < z2) (_ : z1 ≠ z2) (_ : 0 < k1)
      (_ : 0 < k2) (_ : k1 ≠ k2) (_ : 0 ≤ sigma),
      lightBounce z1 z2 k1 sigma
        / lightBounce z1 z2 k2 sigma
      = (1 + k2 * sigma) / (1 + k1 * sigma)
      ∧ sigma = (1 - lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma)
        / (lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma * k1 - k2) := two_wavenumber_identification

public theorem cross_channel_consistency_challenge :
    ∀ {H z1 z2 k sigma M sOpt sGrav : Rat} (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 < M)
      (_ : 0 < z1) (_ : 0 < z2) (_ : z1 ≠ z2) (_ : 0 < k) (_ : 0 ≤ sOpt)
      (_ : 0 ≤ sGrav),
      massDiff H sigma M
        = delta H
            ((LeanPool.BounceInterface.reflect z1 z2
              / lightBounce z1 z2 k sigma - 1) / k) * M
      ∧ (massDiff H sGrav M = delta H sOpt * M
          ↔ sGrav = sOpt) := cross_channel_consistency

public theorem sigma_obstruction_from_gravity_alone_challenge :
    ∀ G M m T R : Rat,
      ¬ ∃ recover : Rat → Rat → Rat → Rat,
        ∀ width : Rat, 0 ≤ width →
          recover (scaleHeight T m (surfaceGravity G M R))
            (jeansParam G M m T R) (escapeSq G M R) = width := sigma_obstruction_from_gravity_alone

public theorem falsification_kill_criteria_challenge :
    ∀ {H sigma e0 s M z1 z2 k y0 : Rat} (_ : 0 < H) (_ : 0 < sigma) (_ : 0 < e0)
      (_ : 0 < s) (_ : 0 < M) (_ : 0 < z1) (_ : 0 < z2) (_ : 0 < k)
      (_ : z1 ≠ z2) {t : Nat},
      (evolveY H sigma y0 t = yStar H sigma
        → y0 = yStar H sigma)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massIn H sigma M < M
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ (z1 < z2 → 0 < lightBounce z1 z2 k sigma)
      ∧ s / e0 < columnStar H sigma e0 s := falsification_kill_criteria

public theorem capstone_gravity_hesitance_atmosphere_challenge :
    ∀ {H sigma e0 s M z1 z2 k G m T R : Rat} (_ : 0 < H) (_ : 0 < sigma) (_ : 0 < e0)
      (_ : 0 < M) (_ : 0 < z1) (_ : 0 < z2) (_ : 0 < k) (_ : z1 ≠ z2),
      columnStar H sigma e0 s
        = s / e0 * (1 + sigma / H)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massDiff H sigma M / massIn H sigma M
        = sigma / H
      ∧ sigma = (LeanPool.BounceInterface.reflect z1 z2
          / lightBounce z1 z2 k sigma - 1) / k
      ∧ (¬ ∃ recover : Rat → Rat → Rat → Rat,
          ∀ width : Rat, 0 ≤ width →
            recover (scaleHeight T m (surfaceGravity G M R))
              (jeansParam G M m T R) (escapeSq G M R) = width) :=
  capstone_gravity_hesitance_atmosphere

public theorem coupled_column_strict_order_challenge :
    ∀ {H sigma escape source lower higher c : Rat}
    (_ : 0 < H) (_ : 0 < sigma) (_ : 0 < escape) (_ : escape < 1) (_ : 0 ≤ source)
    (_ : 0 ≤ lower) (_ : higher ≤ 1) (_ : lower < higher) (_ : 0 < c) (n : Nat),
    (coupledEvolve H sigma escape source (higher, c) (n + 1)).2 <
      (coupledEvolve H sigma escape source (lower, c) (n + 1)).2 :=
  coupled_column_strict_order

public theorem coupled_joint_inverse_challenge :
    ∀ {H sigma z1 z2 k M escape source y0 c0 : Rat}
    (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 < z1) (_ : 0 < z2)
    (_ : z1 ≠ z2) (_ : 0 < k) (_ : 0 < M)
    (_ : (coupledStep H sigma escape source (y0, c0)).1 *
      (coupledStep H sigma escape source (y0, c0)).2 ≠ y0 * c0),
    let first := coupledStep H sigma escape source (y0, c0)
    let second := coupledStep H sigma escape source first
    let width := (LeanPool.BounceInterface.reflect z1 z2 / lightBounce z1 z2 k sigma - 1) / k
    let mass := outsideMassFromReadings H width (y0 * M) (first.1 * M)
    let initialGravity := y0 * M / mass
    let nextGravity := first.1 * M / mass
    let baseline := escapeFromColumns initialGravity c0 nextGravity first.2 second.2
    width = sigma ∧ mass = M ∧ baseline = escape ∧
      sourceFromColumns baseline initialGravity c0 first.2 = source :=
  coupled_joint_inverse

public theorem coupled_evolve_preserves_nonnegative_challenge :
    ∀ {H sigma escape source y c : Rat}
    (_ : 0 < H) (_ : 0 ≤ sigma) (_ : 0 ≤ escape) (_ : escape ≤ 1) (_ : 0 ≤ source)
    (_ : 0 ≤ y) (_ : y ≤ 1) (_ : 0 ≤ c) (n : Nat),
    let current := coupledEvolve H sigma escape source (y, c) n
    0 ≤ current.1 ∧ current.1 ≤ 1 ∧ 0 ≤ current.2 :=
  coupled_evolve_preserves_nonnegative

public theorem sigma_of_lightBounce_challenge :
    ∀ {z1 z2 k sigma : Rat}
    (_ : 0 < z1) (_ : 0 < z2) (_ : z1 ≠ z2)
    (_ : 0 < k) (_ : 0 ≤ sigma),
    sigma = (LeanPool.BounceInterface.reflect z1 z2
        / lightBounce z1 z2 k sigma - 1) / k :=
  sigma_of_lightBounce

public theorem sigma_eq_of_yStar_challenge :
    ∀ {H sigma : Rat} (_ : 0 < H)
    (_ : 0 ≤ sigma),
    sigma = H * (1 - yStar H sigma) / yStar H sigma :=
  sigma_eq_of_yStar

public theorem coupled_equal_exposure_ambiguity_challenge :
    ∀ (H sigma escape source y0 c0 alternate : Rat),
    let first := coupledStep H sigma escape source (y0, c0)
    let second := coupledStep H sigma escape source first
    let adjusted := source + (alternate - escape) * (y0 * c0)
    coupledStep H sigma alternate adjusted (y0, c0) = first ∧
      (coupledStep H sigma alternate adjusted first = second ↔
        alternate = escape ∨ first.1 * first.2 = y0 * c0) :=
  coupled_equal_exposure_ambiguity

public theorem coupled_equilibrium_gravity_specialization_challenge :
    ∀ {H sigma escape source c : Rat}
    (_ : 0 < H) (_ : 0 ≤ sigma) (n : Nat),
    coupledEvolve H sigma escape source (yStar H sigma, c) n =
      (yStar H sigma, evolveC H sigma escape source c n) :=
  coupled_equilibrium_gravity_specialization
