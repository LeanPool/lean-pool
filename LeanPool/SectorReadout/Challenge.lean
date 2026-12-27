/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.SectorReadout.ChainStability
public import LeanPool.SectorReadout.CoupledReadout
public import LeanPool.SectorReadout.Intervals

challenge_pair

open LeanPool.SectorReadout

public theorem constant_readout_minimizes_all_lengths_iff_challenge :
    ∀ (a b c kappa m : Rat),
    (∀ ys : List Rat, profileTotal ys = (ys.length : Rat) * m →
      profileEnergy (wellA a b c) (kappaA kappa) (List.replicate ys.length (sectorA m))
        ≤ profileEnergy (wellA a b c) (kappaA kappa) (ys.map sectorA)) ↔
      0 ≤ a ∧ 0 ≤ a + 4 * kappa
    := sorry

public theorem triple_consistent_iff_challenge :
    ∀ (a b k : Rat),
      (∃ x, a = sectorA x ∧ b = sectorB x ∧ k = stiffness x)
        ↔ b = 1 / 10000000 + a / 102200000
          ∧ k = (12000 / 184471) * a :=
  sorry

public theorem any_channel_determines_triple_challenge :
    ∀ {x y : Rat}
      (_h : sectorA x = sectorA y ∨ sectorB x = sectorB y
        ∨ stiffness x = stiffness y),
      x = y ∧ readoutTriple x = readoutTriple y :=
  sorry

public theorem sectorProduct_eq_iff_challenge :
    ∀ {x y : Rat},
      sectorProduct x = sectorProduct y
        ↔ x = y ∨ x + y = -20 :=
  sorry

public theorem sum_product_unordered_unique_challenge :
    ∀ {a b a' b' : Rat}
      (_hs : a + b = a' + b') (_hp : a * b = a' * b'),
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') :=
  sorry

public theorem sectorGap_pos_iff_challenge :
    ∀ {x : Rat},
      0 < sectorGap x ↔ 20 / 102199999 < x :=
  sorry

public theorem readout_interval_exact_challenge :
    ∀ {lo hi x : Rat},
      InInterval lo hi x
        ↔ InInterval (sectorA lo) (sectorA hi) (sectorA x)
          ∧ InInterval (sectorB lo) (sectorB hi) (sectorB x)
          ∧ InInterval (stiffness lo) (stiffness hi)
              (stiffness x) :=
  sorry

public theorem precision_width_sectorA_iff_challenge :
    ∀ {lo hi w : Rat},
      intervalWidth lo hi ≤ w
        ↔ intervalWidth (sectorA lo) (sectorA hi)
            ≤ (511 / 1000) * w :=
  sorry

public theorem tolerance_pair_obstruction_challenge :
    ∀ {a b ea eb : Rat}
      (_h : eb + ea / 102200000
        < absRat (b - (1 / 10000000 + a / 102200000))),
      ¬ ∃ x, absRat (sectorA x - a) ≤ ea
        ∧ absRat (sectorB x - b) ≤ eb :=
  sorry

public theorem varying_profile_all_channels_challenge :
    ∀ {rho : Field} {i j : Nat}
      (_h : rho i ≠ rho j),
      sectorA (rho i) ≠ sectorA (rho j)
        ∧ sectorB (rho i) ≠ sectorB (rho j)
        ∧ stiffness (rho i) ≠ stiffness (rho j) :=
  sorry

public theorem coupling_zero_readout_iff_challenge :
    ∀ (ys : List Rat),
      profileCoupling ys = 0
        ↔ profileCoupling (ys.map sectorA) = 0
          ∧ profileCoupling (ys.map sectorB) = 0
          ∧ profileCoupling (ys.map stiffness) = 0 :=
  sorry

public theorem coupled_energy_transport_sectorA_challenge :
    ∀ (a b c kappa : Rat) (ys : List Rat),
      profileEnergy (wellA a b c) (kappaA kappa)
          (ys.map sectorA)
        = profileEnergy (quadWell a b c) kappa ys :=
  sorry

public theorem constant_readout_profile_minimizes_challenge :
    ∀ {a b c kappa m : Rat} {n : Nat} {ys : List Rat}
      (_ha : 0 ≤ a) (_hk : 0 ≤ kappa)
      (_hlen : ys.length = n)
      (_htot : profileTotal ys = n * m),
      profileEnergy (wellA a b c) (kappaA kappa)
          (List.replicate n (sectorA m))
        ≤ profileEnergy (wellA a b c) (kappaA kappa)
            (ys.map sectorA) :=
  sorry

public theorem readout_phase_threshold_iff_challenge :
    ∀ {a b c kappa m delta : Rat} (_hd : delta ≠ 0),
      (profileEnergy (wellA a b c) (kappaA kappa)
          [sectorA m + delta, sectorA m - delta]
        < profileEnergy (wellA a b c) (kappaA kappa)
            [sectorA m, sectorA m]
        ↔ a + 2 * kappa < 0)
      ∧ (kappaA kappa = -curvatureA a / 2 ↔ kappa = -a / 2) :=
  sorry

public theorem euler_lagrange_readout_transfer_challenge :
    ∀ {a b c kappa u y v : Rat}
      (_hmin : ∀ eps : Rat,
        profileEnergy (wellA a b c) (kappaA kappa) [u, y, v]
          ≤ profileEnergy (wellA a b c) (kappaA kappa)
              [u, y + eps, v - eps]),
      (quadWellDeriv (curvatureA a) (b * (1000 / 511)) y
          - quadWellDeriv (curvatureA a) (b * (1000 / 511)) v)
        + kappaA kappa * (y - u)
        - 2 * kappaA kappa * (v - y) = 0 :=
  sorry

public theorem constant_readout_minimizes_of_supporting_line_challenge :
    ∀ {f : Rat → Rat} {kappa m s : Rat}
      {n : Nat} {ys : List Rat}
      (_hsup : ∀ y, f m + s * (y - m) ≤ f y)
      (_hk : 0 ≤ kappa)
      (_hlen : ys.length = n)
      (_htot : profileTotal ys = n * m),
      profileEnergy (fun t => f (invA t)) (kappaA kappa)
          (List.replicate n (sectorA m))
        ≤ profileEnergy (fun t => f (invA t)) (kappaA kappa)
            (ys.map sectorA) :=
  sorry
