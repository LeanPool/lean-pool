/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Dynamics
public import LeanPool.PreparedStability.Hessian
public import LeanPool.PreparedStability.Interface
public import LeanPool.PreparedStability.Obstruction
public import LeanPool.PreparedStability.PhaseSeparation
public import LeanPool.PreparedStability.Potential
meta import LeanPoolLinters.Challenge

open LeanPool.PreparedStability

challenge_pair

public theorem splitting_identity_challenge :
    ∀ S0 y d : Rat,
      compF S0 (y + d) + compF S0 (y - d) - 2 * compF S0 y =
        compFpp y * (d * d) +
          (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3) / (2 * 19 ^ 8) :=
  sorry

public theorem compFpp_pos_low_challenge :
    ∀ {y : Rat}, y ≤ 177 → 0 < compFpp y :=
  sorry

public theorem splitting_stable_challenge :
    ∀ {S0 y d : Rat}, 0 ≤ compFpp y →
      2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) :=
  sorry

public theorem two_boundaries_challenge :
    ∀ {S0 rho : Rat}, rho ≤ S0 → rho ≤ 177 →
      0 ≤ compensation S0 rho ∧ 0 < compFpp rho :=
  sorry

public theorem stabConstant_minimizer_challenge :
    ∀ {S0 kappa y s : Rat} {xs : List Rat}, 0 ≤ kappa →
      (∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x) → stabDevSum y xs = 0 →
      stabChainEnergy S0 kappa (List.replicate xs.length y) ≤ stabChainEnergy S0 kappa xs :=
  sorry

public theorem stabRamp_coupling_challenge :
    ∀ {kappa a b : Rat} {k : Nat}, k ≠ 0 →
      stabCoupling kappa (stabRamp a b k) = stabBond kappa a b / k :=
  sorry

public theorem stabSmoothing_threshold_iff_challenge :
    ∀ {kappa a b D : Rat} {k : Nat}, k ≠ 0 →
      (D ≤ stabBond kappa a b - stabCoupling kappa (stabRamp a b k) ↔
        (k : Rat) * D ≤ stabBond kappa a b * ((k : Rat) - 1)) :=
  sorry

public theorem transfer_dissipates_t_mem_challenge :
    ∀ {S0 x y t : Rat}, 0 ≤ compFpp ((x + y) / 2) → 0 ≤ t → t ≤ 2 →
      twoSiteEnergy S0 (x - t * ((x - y) / 2)) (y + t * ((x - y) / 2)) ≤ twoSiteEnergy S0 x y :=
  sorry

public theorem relaxIter_energy_sandwich_challenge :
    ∀ {S0 t x y : Rat}, 0 ≤ compFpp ((x + y) / 2) → 0 ≤ t → t ≤ 2 → ∀ n : Nat,
      2 * compF S0 ((x + y) / 2) ≤
          twoSiteEnergy S0 (relaxIter t n (x, y)).1 (relaxIter t n (x, y)).2 ∧
        twoSiteEnergy S0 (relaxIter t n (x, y)).1 (relaxIter t n (x, y)).2 ≤ twoSiteEnergy S0 x y :=
  sorry

public theorem twoSiteQ_psd_iff_challenge :
    ∀ {a kappa : Rat},
      (∀ x y : Rat, 0 ≤ twoSiteQ a kappa x y) ↔ 0 ≤ a ∧ 0 ≤ a + 2 * kappa :=
  sorry

public theorem chainQ_le_gershgorin_challenge :
    ∀ {a kappa : Rat}, 0 ≤ kappa → ∀ xs : List Rat,
      chainQ a kappa xs ≤ (a + 4 * kappa) * sumSq xs :=
  sorry

public theorem coupledDelta_neg_iff_challenge :
    ∀ {kappa S0 y d : Rat}, d ≠ 0 →
      (coupledDelta kappa S0 y d < 0 ↔ kappa < kappaCrit y d) :=
  sorry

public theorem two_phase_184_beats_uniform_challenge :
    ∀ {kappa S0 : Rat}, kappa ≤ 1 / 5 →
      compF S0 (361 + 184) + compF S0 (361 - 184) + 2 * kappa * (184 * 184) < 2 * compF S0 361 :=
  sorry

public theorem freqMismatch_690_bounds_challenge :
    9 < freqMismatch 690 ∧ freqMismatch 690 < 10 :=
  sorry

public theorem freqMismatch_691_bounds_challenge :
    -1 < freqMismatch 691 ∧ freqMismatch 691 < 0 :=
  sorry
