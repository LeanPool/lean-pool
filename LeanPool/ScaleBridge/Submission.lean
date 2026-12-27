/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ScaleBridge.Anchor
public import LeanPool.ScaleBridge.Dimensionless
public import LeanPool.ScaleBridge.Impedance
public import LeanPool.ScaleBridge.Replication
public import LeanPool.ScaleBridge.ThreeFront
public import LeanPool.ScaleBridge.UnitMonomials

/-! # Scale identifiability exercises -/

challenge_pair

open LeanPool.ScaleBridge

public theorem unitMonomial_invariant_iff :
    ∀ {Quantity Unit : Type} [Fintype Quantity] [Fintype Unit]
    (dimension : Unit → Quantity → ℤ) (exponent : Quantity → ℤ),
    (∀ (scale : Unit → PositiveRat) (x : Quantity → PositiveRat),
      unitMonomial exponent (rescaleUnits dimension scale x) = unitMonomial exponent x) ↔
      ∀ j, unitDegree dimension exponent j = 0
    := LeanPool.ScaleBridge.unitMonomial_invariant_iff

public theorem homogeneous_zero_determined_by_ratio :
    ∀ {f : Rat → Rat → Rat} (_hf : Homogeneous 0 f) {x y : Rat} (_hy : y ≠ 0),
    f x y = f (x / y) 1
    := LeanPool.ScaleBridge.homogeneous_zero_determined_by_ratio

public theorem dimensionless_cannot_recover_scale :
    ∀ {F D : Rat → Rat} (_hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x)
    (_hD : ∀ x : Rat, D (F x) = x) {x : Rat},
    x = 0
    := LeanPool.ScaleBridge.dimensionless_cannot_recover_scale

public theorem density_invariant_iff :
    ∀ {μ lam m v : Rat} (_hlam : lam ≠ 0) (_hv : v ≠ 0) (_hm : m ≠ 0),
    (μ * m) / (lam ^ 3 * v) = m / v ↔ μ = lam ^ 3
    := LeanPool.ScaleBridge.density_invariant_iff

public theorem replication_doubling :
    ∀ {mAtom : Rat} (c a rho v r : Rat),
    girthOf c (2 * r) = 2 * girthOf c r ∧ areaOf a (2 * r) = 4 * areaOf a r
      ∧ massOf rho v (2 * r) = 8 * massOf rho v r
      ∧ atomCount (massOf rho v (2 * r)) mAtom
        = 8 * atomCount (massOf rho v r) mAtom
    := LeanPool.ScaleBridge.replication_doubling

public theorem carbon_anchor_conditional :
    ∀ {rho v c r₁ r₂ : Rat} (_hrho : rho ≠ 0) (_hv : v ≠ 0) (_hc : c ≠ 0)
    (_h : massOf rho v r₁ = massOf rho v r₂),
    girthOf c r₁ = girthOf c r₂ ∧ massOf 8 v 1 = massOf 1 v 2
      ∧ girthOf c 1 ≠ girthOf c 2
    := LeanPool.ScaleBridge.carbon_anchor_conditional

public theorem mass_per_girth_cube :
    ∀ {rho v c r : Rat} (_hc : c ≠ 0) (_hr : r ≠ 0),
    massOf rho v r / (girthOf c r) ^ 3 = rho * v / c ^ 3
    := LeanPool.ScaleBridge.mass_per_girth_cube

public theorem attenKw_self_similar :
    ∀ {c s w lam : Rat} (_hs : s ≠ 0) (_hlam : lam ≠ 0),
    attenKw (kwOf c (s * w) (s * lam)) = attenKw (kwOf c w lam)
    := LeanPool.ScaleBridge.attenKw_self_similar

public theorem attenKw_grow :
    ∀ {s kw : Rat} (_hs : 1 < s) (_hkw : kw ≠ 0),
    attenKw (s * kw) < attenKw kw
    := LeanPool.ScaleBridge.attenKw_grow

public theorem three_percent_iff :
    ∀ {z : Rat} (_hz : 0 < z),
    rSharp z = 3 / 100 ↔ z = 103 / 97
    := LeanPool.ScaleBridge.three_percent_iff

public theorem a3667_attenuated_below_57 :
    ∀ {z t : Rat} (_h1 : 2139 / 1000 ≤ z) (_h2 : z ≤ 3605 / 1000)
    (_ht : 0 ≤ t),
    0 < rEff z t ∧ rEff z t < 57 / 100
    := LeanPool.ScaleBridge.a3667_attenuated_below_57

public theorem rxcj_band :
    ∀ {z : Rat} (_h1 : 896 / 1000 ≤ z) (_h2 : z ≤ 1227 / 1000),
    -7 / 100 < rSharp z ∧ rSharp z < 11 / 100
      ∧ rSharp z * rSharp z < 121 / 10000
    := LeanPool.ScaleBridge.rxcj_band

public theorem two_front_solve_unique :
    ∀ {W₁ W₂ y₁ y₂ : Rat} (_hW : W₁ ≠ W₂),
    ∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂
      ∧ ∀ a' b' : Rat, loadModel a' b' W₁ = y₁
        → loadModel a' b' W₂ = y₂ → a' = a ∧ b' = b
    := LeanPool.ScaleBridge.two_front_solve_unique

public theorem third_front_consistent_iff :
    ∀ {W₁ W₂ W₃ y₁ y₂ y₃ : Rat} (_hW : W₁ ≠ W₂),
    (∃ a b : Rat, loadModel a b W₁ = y₁ ∧ loadModel a b W₂ = y₂
      ∧ loadModel a b W₃ = y₃)
      ↔ (W₃ - W₁) * (y₂ - y₁) = (W₂ - W₁) * (y₃ - y₁)
    := LeanPool.ScaleBridge.third_front_consistent_iff

public theorem one_front_underdetermined :
    ∀ (W y a' : Rat),
    ∃ b' : Rat, loadModel a' b' W = y
    := LeanPool.ScaleBridge.one_front_underdetermined

public theorem bridge_characterization :
    ∀ (s : Rat),
    latticeMass * s = electronAnchor ↔ s = 511 / 19000
    := LeanPool.ScaleBridge.bridge_characterization

public theorem ipr_bounds :
    ∀ {xs : List Rat} (_hn : xs.length ≠ 0) (_h : sumSq xs = 1),
    1 / (xs.length : Rat) ≤ sumFourth xs ∧ sumFourth xs ≤ 1
    := LeanPool.ScaleBridge.ipr_bounds

public theorem scale_missing_obstruction :
    (∀ F D : Rat → Rat, (∀ s x : Rat, s ≠ 0 → F (s * x) = F x)
      → (∀ x : Rat, D (F x) = x) → False)
    ∧ (∀ c : Rat, kwOf c 1 1 = kwOf c 2 2 ∧ (1 : Rat) ≠ 2)
    ∧ (bounceOfPair 2 1 = bounceOfPair 4 2 ∧ (2 : Rat) ≠ 4)
    ∧ (∀ v c : Rat, c ≠ 0 → massOf 8 v 1 = massOf 1 v 2
      ∧ girthOf c 1 ≠ girthOf c 2)
    ∧ (∀ a : Rat, latticeMass * (a / latticeMass) = a)
    := LeanPool.ScaleBridge.scale_missing_obstruction
