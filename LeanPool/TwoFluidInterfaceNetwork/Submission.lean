/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.TwoFluidInterfaceNetwork.Attainment
public import LeanPool.TwoFluidInterfaceNetwork.Basic
public import LeanPool.TwoFluidInterfaceNetwork.Evolution
public import LeanPool.TwoFluidInterfaceNetwork.Falsification
public import LeanPool.TwoFluidInterfaceNetwork.Regimes

open LeanPool.TwoFluidInterfaceNetwork

challenge_pair

theorem interface_velocity_law_challenge :
∀ {p q f g f' : Rat} (_hp : 0 < p) (_hq : 0 < q),
    velocity p q f g * (p + q) = f - g
      ∧ (0 < velocity p q f g ↔ g < f)
      ∧ (velocity p q f g < 0 ↔ f < g)
      ∧ (velocity p q f g = 0 ↔ f = g)
      ∧ (f < f' → velocity p q f g < velocity p q f' g)
      ∧ velocity p q f g = - velocity q p g f := interface_velocity_law

theorem reflection_readout_and_inversion_challenge :
∀ {p q : Rat} (_hp : 0 < p) (_hq : 0 < q),
    -1 < refl p q ∧ refl p q < 1
      ∧ (0 < refl p q ↔ p < q)
      ∧ (refl p q = 0 ↔ p = q)
      ∧ ratioOfRefl (refl p q) = q / p
      ∧ refl q p = - refl p q
      ∧ transmitted p q
          = 4 * p * q / ((p + q) * (p + q))
      ∧ 0 < transmitted p q
      ∧ refl p q * refl p q + transmitted p q = 1 := reflection_readout_and_inversion

theorem width_step_deviation_challenge :
∀ {c s w : Rat} (_hc : c ≠ 0),
    widthStep c s (eqWidth c s) = eqWidth c s
      ∧ widthStep c s w - eqWidth c s
          = (1 - c) * (w - eqWidth c s)
      ∧ widthStep c s w - w = s - c * w
      ∧ (widthStep c s w = w ↔ w = eqWidth c s) := width_step_deviation

theorem width_closed_form_challenge :
∀ {c s w : Rat} (_hc : c ≠ 0) (n : Nat),
    widthIter c s w n - eqWidth c s
        = powR (1 - c) n * (w - eqWidth c s)
      ∧ absR (widthIter c s w n - eqWidth c s)
          = powR (absR (1 - c)) n
            * absR (w - eqWidth c s) := width_closed_form

theorem position_evolution_closed_form_challenge :
∀ {x v : Rat} (n : Nat),
    posIter x v n = x + n * v
      ∧ posIter x v (n + 1) - posIter x v n = v
      ∧ (v = 0 → posIter x v n = x) := position_evolution_closed_form

theorem gap_evolution_closed_form_challenge :
∀ {x1 x2 v1 v2 : Rat} (n : Nat),
    gapIter x1 x2 v1 v2 n
        = (x2 - x1) + n * (v2 - v1)
      ∧ gapIter x1 x2 v1 v2 (n + 1)
          - gapIter x1 x2 v1 v2 n = v2 - v1 := gap_evolution_closed_form

theorem width_equilibrium_attainment_challenge :
∀ {c s w eps : Rat} (_hc0 : 0 < c) (_hc2 : c < 2)
    (_heps : 0 < eps),
    ∃ n : Nat,
      absR (widthIter c s w n - eqWidth c s) < eps := width_equilibrium_attainment

theorem width_finite_arrival_characterization_challenge :
∀ {c s w : Rat} (_hc : c ≠ 0) (n : Nat),
    widthIter c s w n = eqWidth c s
      ↔ w = eqWidth c s ∨ (n ≠ 0 ∧ c = 1) := width_finite_arrival_characterization

theorem driven_attainment_challenge :
∀ {c w t p q g u : Rat} (_hp : 0 < p) (_hq : 0 < q),
    (∃ s : Rat, widthStep c s w = t
        ∧ ∀ s' : Rat, widthStep c s' w = t → s' = s)
      ∧ (∃ f : Rat, velocity p q f g = u
        ∧ ∀ f' : Rat, velocity p q f' g = u → f' = f) := driven_attainment

theorem position_target_attainment_challenge :
∀ {x v t : Rat},
    ((∃ n : Nat, t ≤ posIter x v n) ↔ t ≤ x ∨ 0 < v)
      ∧ ((∃ n : Nat, posIter x v n ≤ t) ↔ x ≤ t ∨ v < 0) := position_target_attainment

theorem compression_regimes_challenge :
∀ {c s w : Rat} (_hc : c ≠ 0) (_hw : w ≠ eqWidth c s),
    (c = 1 → widthStep c s w = eqWidth c s)
      ∧ (c = 2 → widthStep c s w - eqWidth c s
          = - (w - eqWidth c s)
        ∧ absR (widthStep c s w - eqWidth c s)
          = absR (w - eqWidth c s))
      ∧ (2 < c → absR (w - eqWidth c s)
          < absR (widthStep c s w - eqWidth c s))
      ∧ (c < 0 → absR (w - eqWidth c s)
          < absR (widthStep c s w - eqWidth c s))
      ∧ (0 < c → c < 2 → c ≠ 1 →
          absR (widthStep c s w - eqWidth c s)
            < absR (w - eqWidth c s))
      ∧ (1 < c → (widthStep c s w - eqWidth c s)
            * (w - eqWidth c s) < 0) := compression_regimes

theorem gap_collision_regimes_challenge :
∀ {x1 x2 v1 v2 : Rat},
    ((∃ n : Nat, gapIter x1 x2 v1 v2 n ≤ 0)
      ↔ x2 - x1 ≤ 0 ∨ v2 < v1)
      ∧ (0 < x2 - x1 → v1 ≤ v2 → ∀ n : Nat,
          x2 - x1 ≤ gapIter x1 x2 v1 v2 n) := gap_collision_regimes

theorem sigma_identification_and_obstruction_challenge :
∀ {c s w t p q : Rat} (_hc : c ≠ 0) (_ht : t ≠ 0)
    (_hp : 0 < p) (_hq : 0 < q),
    (eqWidth c s = w ↔ s = c * w)
      ∧ eqWidth (t * c) (t * s) = eqWidth c s
      ∧ (w ≠ 0 → eqWidth c s = w → c = s / w)
      ∧ ratioOfRefl (refl p q) = q / p := sigma_identification_and_obstruction

theorem falsification_kill_criteria_challenge :
∀ {c s w p q f g : Rat} (_hc0 : 0 < c) (_hc2 : c < 2)
    (_hp : 0 < p) (_hq : 0 < q),
    widthStep c s (eqWidth c s) = eqWidth c s
      ∧ (w ≠ eqWidth c s → c ≠ 1 →
          absR (widthStep c s w - eqWidth c s)
            < absR (w - eqWidth c s))
      ∧ (velocity p q f g = 0 ↔ f = g)
      ∧ refl p q * refl p q + transmitted p q = 1 := falsification_kill_criteria

theorem capstone_two_fluid_interface_network_challenge :
∀ {p q f g c s w x1 x2 eps : Rat}
    (_hp : 0 < p) (_hq : 0 < q) (_hc0 : 0 < c)
    (_hc2 : c < 2) (_heps : 0 < eps) (n : Nat),
    velocity p q f g * (p + q) = f - g
      ∧ (∃ m : Nat,
          absR (widthIter c s w m - eqWidth c s) < eps)
      ∧ gapIter x1 x2 (velocity p q f g)
            (velocity q p g f) n
          = (x2 - x1) + n * (-2 * velocity p q f g)
      ∧ refl p q * refl p q + transmitted p q = 1
      ∧ (eqWidth c s = w ↔ s = c * w) := capstone_two_fluid_interface_network

