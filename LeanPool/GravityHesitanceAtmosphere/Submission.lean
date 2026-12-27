/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.GravityHesitanceAtmosphere.Attainment
public import LeanPool.GravityHesitanceAtmosphere.Basic
public import LeanPool.GravityHesitanceAtmosphere.Evolution
public import LeanPool.GravityHesitanceAtmosphere.Falsification
public import LeanPool.GravityHesitanceAtmosphere.Regimes

open LeanPool.GravityHesitanceAtmosphere

challenge_pair

public theorem scale_height_jeans_escape_relations_challenge :
    ∀ {G M m T R : Rat} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m) (hT : 0 < T) (hR : 0 < R),
      jeansParam G M m T R
        = R / scaleHeight T m (surfaceGravity G M R)
      ∧ escapeSq G M R
        = 2 * surfaceGravity G M R * R
      ∧ jeansParam G M m T R
        = escapeSq G M R / (2 * thermalSq T m)
      ∧ 0 < scaleHeight T m (surfaceGravity G M R) := scale_height_jeans_escape_relations

public theorem hesitance_mass_difference_challenge :
    ∀ {H sigma M : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (hM : 0 < M),
      massIn H sigma M = yStar H sigma * M
      ∧ massDiff H sigma M = delta H sigma * M
      ∧ massDiff H sigma M / massIn H sigma M
        = sigma / H
      ∧ sigma = H * delta H sigma
          / (1 - delta H sigma)
      ∧ (massIn H sigma M < M ↔ 0 < sigma)
      ∧ effHeight H sigma = H / yStar H sigma := hesitance_mass_difference

public theorem gravity_relaxation_evolution_challenge :
    ∀ {H sigma y0 y1 y2 : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (t : Nat),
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
    ∀ {H sigma e0 s c0 : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1)
      (hsrc : 0 ≤ s) (hc0 : 0 ≤ c0) (t : Nat),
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
    ∀ {H sigma y0 eps : Rat} (hH : 0 < H) (hs : 0 < sigma) (heps : 0 < eps) {t : Nat} (ht : 0 < t),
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
    ∀ {H sigma e0 s c0 eps : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (he0 : 0 < e0) (he1 : e0 ≤ 1)
      (hr : 0 < retention H sigma e0) (heps : 0 < eps) {t : Nat} (ht : 0 < t),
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
    ∀ {H s1 s2 e0 s c0 : Rat} (hH : 0 < H) (h1 : 0 ≤ s1) (h12 : s1 < s2) (he0 : 0 < e0)
      (he1 : e0 ≤ 1) (hsrc : 0 < s) (hc0 : 0 < c0) {t : Nat} (ht : 0 < t),
      escapeFrac H s2 e0 < escapeFrac H s1 e0
      ∧ retention H s1 e0 < retention H s2 e0
      ∧ columnStar H s1 e0 s < columnStar H s2 e0 s
      ∧ evolveC H s1 e0 0 c0 t
        < evolveC H s2 e0 0 c0 t := retention_comparison

public theorem layer_profile_column_challenge :
    ∀ {H sigma rho0 : Rat} (hH : 0 < H) (hs : 0 < sigma) (hr : 0 ≤ rho0) (n : Nat),
      sumR (layerDensity H sigma rho0) n
        = rho0 * (effHeight H sigma / sigma)
          * (1 - powR (yStar H sigma) n)
      ∧ sumR (layerDensity H sigma rho0) n
        ≤ rho0 * (effHeight H sigma / sigma)
      ∧ (∀ k : Nat, 0 ≤ layerDensity H sigma rho0 k) := layer_profile_column

public theorem light_bounce_attenuation_challenge :
    ∀ {z1 z2 k sigma : Rat} (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 < k) (hs : 0 < sigma)
      (hne : z1 ≠ z2),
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
    ∀ {z1 z2 k s1 s2 : Rat} (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2) (hk : 0 < k)
      (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hz : z1 < z2),
      s1 = (LeanPool.BounceInterface.reflect z1 z2
        / lightBounce z1 z2 k s1 - 1) / k
      ∧ (lightBounce z1 z2 k s1
          = lightBounce z1 z2 k s2 → s1 = s2)
      ∧ (s1 < s2
          → lightBounce z1 z2 k s2
            < lightBounce z1 z2 k s1) := light_bounce_identifies_sigma

public theorem two_wavenumber_identification_challenge :
    ∀ {z1 z2 k1 k2 sigma : Rat} (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2) (hk1 : 0 < k1)
      (hk2 : 0 < k2) (hk : k1 ≠ k2) (hs : 0 ≤ sigma),
      lightBounce z1 z2 k1 sigma
        / lightBounce z1 z2 k2 sigma
      = (1 + k2 * sigma) / (1 + k1 * sigma)
      ∧ sigma = (1 - lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma)
        / (lightBounce z1 z2 k1 sigma
            / lightBounce z1 z2 k2 sigma * k1 - k2) := two_wavenumber_identification

public theorem cross_channel_consistency_challenge :
    ∀ {H z1 z2 k sigma M sOpt sGrav : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) (hM : 0 < M)
      (h1 : 0 < z1) (h2 : 0 < z2) (hne : z1 ≠ z2) (hk : 0 < k) (hOpt : 0 ≤ sOpt)
      (hGrav : 0 ≤ sGrav),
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
    ∀ {H sigma e0 s M z1 z2 k y0 : Rat} (hH : 0 < H) (hs : 0 < sigma) (he0 : 0 < e0)
      (hsrc : 0 < s) (hM : 0 < M) (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 < k)
      (hne : z1 ≠ z2) {t : Nat} (ht : 0 < t),
      (evolveY H sigma y0 t = yStar H sigma
        → y0 = yStar H sigma)
      ∧ escapeFrac H sigma e0 < e0
      ∧ massIn H sigma M < M
      ∧ absR (lightBounce z1 z2 k sigma)
        < absR (LeanPool.BounceInterface.reflect z1 z2)
      ∧ (z1 < z2 → 0 < lightBounce z1 z2 k sigma)
      ∧ s / e0 < columnStar H sigma e0 s := falsification_kill_criteria

public theorem capstone_gravity_hesitance_atmosphere_challenge :
    ∀ {H sigma e0 s M z1 z2 k G m T R : Rat} (hH : 0 < H) (hs : 0 < sigma) (he0 : 0 < e0)
      (hM : 0 < M) (h1 : 0 < z1) (h2 : 0 < z2) (hk : 0 < k) (hne : z1 ≠ z2),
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
