/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Dynamics
public import LeanPool.PreparedStability.Hessian
public import LeanPool.PreparedStability.Interface
public import LeanPool.PreparedStability.Obstruction
public import LeanPool.PreparedStability.PhaseSeparation
public import LeanPool.PreparedStability.Potential

namespace LeanPool.PreparedStability

challenge_pair

theorem splitting_identity_challenge (S0 y d : Rat) :
    compF S0 (y + d) + compF S0 (y - d) - 2 * compF S0 y = compFpp y * (d * d) + (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3) / (2 * 19 ^ 8) := splitting_identity S0 y d

theorem compFpp_pos_low_challenge {y : Rat} (h : y ≤ 177) :
    0 < compFpp y := compFpp_pos_low h

theorem splitting_stable_challenge {S0 y d : Rat} (h : 0 ≤ compFpp y) :
    2 * compF S0 y ≤ compF S0 (y + d) + compF S0 (y - d) := splitting_stable h

theorem two_boundaries_challenge {S0 rho : Rat} (hS : rho ≤ S0) (hstab : rho ≤ 177) :
    0 ≤ compensation S0 rho ∧ 0 < compFpp rho := two_boundaries hS hstab

theorem stabConstant_minimizer_challenge {S0 kappa y s : Rat} {xs : List Rat} (hk : 0 ≤ kappa) (hsupp : ∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x) (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y) ≤ stabChainEnergy S0 kappa xs := stabConstant_minimizer hk hsupp hmean

theorem stabRamp_coupling_challenge {kappa a b : Rat} {k : Nat} (hk : k ≠ 0) :
    stabCoupling kappa (stabRamp a b k) = stabBond kappa a b / k := stabRamp_coupling hk

theorem stabSmoothing_threshold_iff_challenge {kappa a b D : Rat} {k : Nat} (hk : k ≠ 0) :
    D ≤ stabBond kappa a b - stabCoupling kappa (stabRamp a b k) ↔ (k : Rat) * D ≤ stabBond kappa a b * ((k : Rat) - 1) := stabSmoothing_threshold_iff hk

theorem transfer_dissipates_t_mem_challenge {S0 x y t : Rat} (hq : 0 ≤ compFpp ((x + y) / 2)) (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    twoSiteEnergy S0 (x - t * ((x - y) / 2)) (y + t * ((x - y) / 2)) ≤ twoSiteEnergy S0 x y := transfer_dissipates_t_mem hq h0 h2

theorem relaxIter_energy_sandwich_challenge {S0 t x y : Rat} (hq : 0 ≤ compFpp ((x + y) / 2)) (h0 : 0 ≤ t) (h2 : t ≤ 2) (n : Nat) :
    2 * compF S0 ((x + y) / 2) ≤ twoSiteEnergy S0 (relaxIter t n (x, y)).1 (relaxIter t n (x, y)).2 ∧ twoSiteEnergy S0 (relaxIter t n (x, y)).1 (relaxIter t n (x, y)).2 ≤ twoSiteEnergy S0 x y := relaxIter_energy_sandwich hq h0 h2 n

theorem twoSiteQ_psd_iff_challenge {a kappa : Rat} :
    (∀ x y : Rat, 0 ≤ twoSiteQ a kappa x y) ↔ 0 ≤ a ∧ 0 ≤ a + 2 * kappa := twoSiteQ_psd_iff

theorem chainQ_le_gershgorin_challenge {a kappa : Rat} (hk : 0 ≤ kappa) (xs : List Rat) :
    chainQ a kappa xs ≤ (a + 4 * kappa) * sumSq xs := chainQ_le_gershgorin hk xs

theorem coupledDelta_neg_iff_challenge {kappa S0 y d : Rat} (hd : d ≠ 0) :
    coupledDelta kappa S0 y d < 0 ↔ kappa < kappaCrit y d := coupledDelta_neg_iff hd

theorem two_phase_184_beats_uniform_challenge {kappa S0 : Rat} (hk : kappa ≤ 1 / 5) :
    compF S0 (361 + 184) + compF S0 (361 - 184) + 2 * kappa * (184 * 184) < 2 * compF S0 361 := two_phase_184_beats_uniform hk

theorem common_freq_bracket_challenge {y : Rat} (h : c19w y = y) :
    690 < y ∧ y < 691 := common_freq_bracket h

theorem common_freq_unique_challenge {a b : Rat} (ha : c19w a = a) (hb : c19w b = b) :
    a = b := common_freq_unique ha hb

end LeanPool.PreparedStability
