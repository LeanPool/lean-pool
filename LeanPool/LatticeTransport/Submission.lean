/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LatticeTransport.Basic
public import LeanPool.LatticeTransport.Dispersion
public import LeanPool.LatticeTransport.Energy
public import LeanPool.LatticeTransport.Falsification
public import LeanPool.LatticeTransport.Propagation
meta import LeanPoolLinters.Challenge

open LeanPool.LatticeTransport

challenge_pair

public theorem evolve_is_solution_challenge :
    ∀ (c : Rat)
    (u0 u1 : Nat → Rat),
    (∀ x, evolve c u0 u1 0 x = u0 x)
      ∧ (∀ x, evolve c u0 u1 1 x = u1 x)
      ∧ Sol c (evolve c u0 u1) :=
  _root_.LeanPool.LatticeTransport.evolve_is_solution

public theorem solution_unique_challenge :
    ∀ {c : Rat}
    {u v : Nat → Nat → Rat}
    (_hu : Sol c u) (_hv : Sol c v)
    (_h0 : ∀ x, u 0 x = v 0 x)
    (_h1 : ∀ x, u 1 x = v 1 x),
    ∀ t x, u t x = v t x :=
  _root_.LeanPool.LatticeTransport.solution_unique

public theorem superposition_reversal_challenge :
    ∀ {c : Rat}
    {u v : Nat → Nat → Rat}
    (_hu : Sol c u) (_hv : Sol c v) (k : Rat),
    Sol c (fun t x => u t x + v t x)
      ∧ Sol c (fun t x => k * u t x)
      ∧ Sol c (fun t x => u t x - v t x)
      ∧ ∀ t x, u t x = 2 * u (t + 1) x
          + c * lap (u (t + 1)) x - u (t + 2) x :=
  _root_.LeanPool.LatticeTransport.superposition_reversal

public theorem finite_speed_challenge :
    ∀ {c : Rat}
    {u : Nat → Nat → Rat} (_hu : Sol c u) {a b : Nat}
    (_h0r : SupportedRight (u 0) b)
    (_h1r : SupportedRight (u 1) b)
    (_h0l : SupportedLeft (u 0) a)
    (_h1l : SupportedLeft (u 1) a),
    ∀ t x, (b + t < x → u t x = 0)
      ∧ (x + t < a → u t x = 0) :=
  _root_.LeanPool.LatticeTransport.finite_speed

public theorem domain_of_dependence_challenge :
    ∀ {c : Rat}
    {u v : Nat → Nat → Rat}
    (_hu : Sol c u) (_hv : Sol c v),
    ∀ t x, ConeAgree (u 0) (u 1) (v 0) (v 1) t x →
      u t x = v t x :=
  _root_.LeanPool.LatticeTransport.domain_of_dependence

public theorem front_sharp_challenge :
    ∀ {c : Rat} (_hc : c ≠ 0),
    ∀ t, evolve c (fun _ => 0) (deltaAt 0) (t + 1)
        t = c ^ t
      ∧ evolve c (fun _ => 0) (deltaAt 0) (t + 1)
          t ≠ 0
      ∧ ∀ x, t < x →
          evolve c (fun _ => 0) (deltaAt 0) (t + 1) x
            = 0 :=
  _root_.LeanPool.LatticeTransport.front_sharp

public theorem no_superluminal_signal_challenge :
    ∀ {c : Rat}
    {u v : Nat → Nat → Rat}
    (_hu : Sol c u) (_hv : Sol c v) {a b : Nat}
    (_h0r : SupportedRight (u 0) b)
    (_h1r : SupportedRight (u 1) b)
    (_h0l : SupportedLeft (u 0) a)
    (_h1l : SupportedLeft (u 1) a),
    (∀ t x, b + t < x → u t x = 0)
      ∧ (∀ t x, x + t < a → u t x = 0)
      ∧ (∀ t x, u t x ≠ 0 →
          x ≤ b + t ∧ a ≤ x + t)
      ∧ (∀ t x,
          ConeAgree (u 0) (u 1) (v 0) (v 1) t x →
          u t x = v t x) :=
  _root_.LeanPool.LatticeTransport.no_superluminal_signal

public theorem energy_flux_identity_challenge :
    ∀ {c : Rat}
    {u : Nat → Nat → Rat} (_hu : Sol c u)
    (t N : Nat) (_hN : 1 ≤ N),
    energy c u (t + 1) N - energy c u t N
      = flux c u t N :=
  _root_.LeanPool.LatticeTransport.energy_flux_identity

public theorem energy_conserved_zero_flux_challenge :
    ∀ {c : Rat}
    {u : Nat → Nat → Rat} (_hu : Sol c u)
    (t N : Nat) (_hN : 1 ≤ N),
    (flux c u t N = 0 →
        energy c u (t + 1) N = energy c u t N)
      ∧ (u (t + 1) 1 = u (t + 1) 0 →
          u (t + 1) N = u (t + 1) (N - 1) →
          energy c u (t + 1) N = energy c u t N)
      ∧ (∀ {a b : Nat},
          SupportedRight (u 0) b →
          SupportedRight (u 1) b →
          SupportedLeft (u 0) a →
          SupportedLeft (u 1) a →
          t + 2 < a → b + t + 3 < N →
          energy c u (t + 1) N = energy c u t N) :=
  _root_.LeanPool.LatticeTransport.energy_conserved_zero_flux

public theorem energy_nonneg_stable_challenge :
    ∀ {c : Rat}
    (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1)
    (u : Nat → Nat → Rat) (t N : Nat) (_hN : 1 ≤ N),
    0 ≤ energy c u t N
      ∧ (1 / 4) * ((u (t + 1) 0 - u t 0)
            * (u (t + 1) 0 - u t 0)
          + (u (t + 1) (N - 1) - u t (N - 1))
            * (u (t + 1) (N - 1) - u t (N - 1)))
        ≤ energy c u t N :=
  _root_.LeanPool.LatticeTransport.energy_nonneg_stable

public theorem dispersion_relation_challenge :
    ∀ (c : Rat),
    spatialSymbol 1 = 0
      ∧ spatialSymbol (-1) = 4
      ∧ (∀ z : Rat, z ≠ 0 →
          spatialSymbol z
            = -((z - 1) * (z - 1)) / z)
      ∧ (∀ κ : Rat, disc c κ = c * κ * (c * κ - 4))
      ∧ (∀ κ : Rat, disc c κ ≤ 0
          ↔ 0 ≤ c * κ ∧ c * κ ≤ 4)
      ∧ (∀ κ r : Rat, disc c κ < 0 →
          r * r - (2 - c * κ) * r + 1 ≠ 0)
      ∧ (∀ z : Rat, z ≠ 0 → spatialSymbol z ≤ 0 ∨ 4 ≤ spatialSymbol z) :=
  _root_.LeanPool.LatticeTransport.dispersion_relation

public theorem group_velocity_bound_challenge :
    ∀ {c A : Rat}
    (_hc0 : 0 < c) (_hc1 : c ≤ 1)
    (_hA0 : 0 ≤ A) (_hA1 : A < 1),
    0 < groupVelSq c A
      ∧ groupVelSq c A ≤ c
      ∧ groupVelSq c A ≤ 1
      ∧ groupVelSq c 0 = c :=
  _root_.LeanPool.LatticeTransport.group_velocity_bound

public theorem stability_threshold_challenge :
    ∀ (c : Rat),
    (∀ κ : Rat, 0 ≤ κ → κ ≤ 4 → disc c κ ≤ 0)
      ↔ 0 ≤ c ∧ c ≤ 1 :=
  _root_.LeanPool.LatticeTransport.stability_threshold

public theorem checkerboard_amplitude_growth_challenge :
    ∀ {c : Rat}, (c < 0 ∨ 1 < c) → CheckerboardGrowth c :=
  _root_.LeanPool.LatticeTransport.checkerboard_amplitude_growth

public theorem falsification_kill_criteria_challenge :
    ∀ {c : Rat}
    {u : Nat → Nat → Rat} {a b t x N : Nat}
    {A κ : Rat},
    (u t x ≠ 0 → b + t < x →
        ¬Sol c u ∨ ¬SupportedRight (u 0) b
          ∨ ¬SupportedRight (u 1) b)
      ∧ (u t x ≠ 0 → x + t < a →
          ¬Sol c u ∨ ¬SupportedLeft (u 0) a
            ∨ ¬SupportedLeft (u 1) a)
      ∧ (1 ≤ N →
          energy c u (t + 1) N - energy c u t N
            ≠ flux c u t N →
          ¬Sol c u)
      ∧ (0 ≤ A → A < 1 → 1 < groupVelSq c A →
          ¬(0 < c ∧ c ≤ 1))
      ∧ (0 ≤ κ → κ ≤ 4 → 0 < disc c κ →
          c < 0 ∨ 1 < c) :=
  _root_.LeanPool.LatticeTransport.falsification_kill_criteria

public theorem capstone_lattice_transport_challenge :
    ∀ {c : Rat}
    {u : Nat → Nat → Rat} (_hu : Sol c u)
    {a b : Nat}
    (_h0r : SupportedRight (u 0) b)
    (_h1r : SupportedRight (u 1) b)
    (_h0l : SupportedLeft (u 0) a)
    (_h1l : SupportedLeft (u 1) a),
    (∀ t x, (b + t < x → u t x = 0)
        ∧ (x + t < a → u t x = 0))
      ∧ (∀ t N, 1 ≤ N →
          energy c u (t + 1) N - energy c u t N
            = flux c u t N)
      ∧ ((0 ≤ c ∧ c ≤ 1) →
          (∀ t N, 1 ≤ N → 0 ≤ energy c u t N)
            ∧ (∀ κ : Rat, 0 ≤ κ → κ ≤ 4 →
                disc c κ ≤ 0)
            ∧ (∀ A : Rat, 0 < c → 0 ≤ A → A < 1 →
                groupVelSq c A ≤ c))
      ∧ ((c < 0 ∨ 1 < c) → CheckerboardGrowth c)
      ∧ (c ≠ 0 → ∀ t,
          evolve c (fun _ => 0) (deltaAt 0) (t + 1) t
            = c ^ t
            ∧ evolve c (fun _ => 0) (deltaAt 0)
                (t + 1) t ≠ 0) :=
  _root_.LeanPool.LatticeTransport.capstone_lattice_transport
