/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Basic
public import LeanPool.DiscreteSoliton.Energy
public import LeanPool.DiscreteSoliton.Falsification
public import LeanPool.DiscreteSoliton.Stationary
public import LeanPool.DiscreteSoliton.Tail
meta import LeanPoolLinters.Challenge

/-!
# DiscreteSoliton exercises

Statements for the registered rational model results.
-/

open LeanPool.DiscreteSoliton

challenge_pair

public theorem amplitude_width_sym_challenge :
    ∀ {C gamma mu A : Rat}, A ≠ 0 → gamma ≠ 0 → dimerEq C gamma mu A A →
      gamma * sq A = mu + C
        ∧ sq A = symSq C gamma mu
        ∧ (∀ C2 s2 : Rat, gamma * s2 = mu + C2 ->
            gamma * (s2 - sq A) = C2 - C) :=
  _root_.LeanPool.DiscreteSoliton.amplitude_width_sym

public theorem antisym_branch_challenge :
    ∀ {C gamma mu A : Rat}, A ≠ 0 → dimerEq C gamma mu A (-A) →
      gamma * sq A = mu - C
        ∧ (∀ muS : Rat, gamma * sq A = muS + C ->
            mu - muS = 2 * C)
        ∧ (0 < C -> ∀ muS : Rat,
            gamma * sq A = muS + C -> muS < mu) :=
  _root_.LeanPool.DiscreteSoliton.antisym_branch

public theorem focusing_existence_regime_challenge :
    ∀ {C gamma mu : Rat}, gamma ≠ 0 →
      ((∃ s : Rat, 0 < s ∧ gamma * s = mu + C)
        ↔ (0 < gamma ∧ -C < mu)
          ∨ (gamma < 0 ∧ mu < -C)) :=
  _root_.LeanPool.DiscreteSoliton.focusing_existence_regime

public theorem rational_symmetric_dimer_iff_challenge :
    ∀ {C gamma mu : Rat}, gamma ≠ 0 →
      ((∃ A : Rat, A ≠ 0 ∧ dimerEq C gamma mu A A) ↔
        ∃ A : Rat, A ≠ 0 ∧ sq A = symSq C gamma mu) :=
  _root_.LeanPool.DiscreteSoliton.rational_symmetric_dimer_iff

public theorem asymmetric_dimer_characterization_challenge :
    ∀ {C gamma mu u v : Rat}, u ≠ v → u + v ≠ 0 → dimerEq C gamma mu u v →
      gamma * (u * v) = -C
        ∧ gamma * (sq u + sq v) = mu
        ∧ gamma * sq (u - v) = mu + 2 * C
        ∧ gamma * sq (u + v) = mu - 2 * C
        ∧ (0 < C -> 0 < gamma ->
            u * v < 0 ∧ 0 < mu ∧ 2 * C < mu) :=
  _root_.LeanPool.DiscreteSoliton.asymmetric_dimer_characterization

public theorem rational_asymmetric_dimer_iff_challenge :
    ∀ {C gamma mu : Rat},
      (∃ u v : Rat, u ≠ v ∧ u + v ≠ 0 ∧ dimerEq C gamma mu u v) ↔
        ∃ s d : Rat, s ≠ 0 ∧ d ≠ 0 ∧
          gamma * sq s = mu - 2 * C ∧ gamma * sq d = mu + 2 * C :=
  _root_.LeanPool.DiscreteSoliton.rational_asymmetric_dimer_iff

public theorem geometric_tail_linear_challenge :
    ∀ {C mu A r : Rat}, A ≠ 0 → r ≠ 0 →
      (linEq C mu (geom A r)
        ↔ mu * r = -C * (1 + sq r)) :=
  _root_.LeanPool.DiscreteSoliton.geometric_tail_linear

public theorem tail_band_exclusion_challenge :
    ∀ {C mu r : Rat}, 0 < C → mu * r = -C * (1 + sq r) →
      (0 < r -> r < 1 -> mu < -2 * C)
        ∧ (-1 < r -> r < 0 -> 2 * C < mu)
        ∧ (r = 1 -> mu = -2 * C)
        ∧ (r = -1 -> mu = 2 * C) :=
  _root_.LeanPool.DiscreteSoliton.tail_band_exclusion

public theorem nonlinear_geometric_obstruction_challenge :
    ∀ {C gamma mu A r : Rat}, gamma ≠ 0 → A ≠ 0 → r ≠ 0 → sq r ≠ 1 →
      ¬ statEq C gamma mu (geom A r) :=
  _root_.LeanPool.DiscreteSoliton.nonlinear_geometric_obstruction

public theorem tail_decay_induction_challenge :
    ∀ {u : Nat -> Rat}, ∀ {q : Rat}, 0 ≤ q → q ≤ 1 → (∀ n, sq (u (n + 1)) ≤ q * sq (u n)) →
      (∀ n, sq (u n) ≤ rpow q n * sq (u 0))
        ∧ (∀ N, normUpTo u N ≤ sq (u 0) * geomSum q N)
        ∧ (∀ N, (1 - q) * normUpTo u N ≤ sq (u 0)) :=
  _root_.LeanPool.DiscreteSoliton.tail_decay_induction

public theorem recurrence_tail_step_bound_challenge :
    ∀ {C gamma mu : Rat}, ∀ {u : Nat -> Rat}, statEq C gamma mu u → ∀ (n : Nat),
      sq C * sq (u (n + 2))
        ≤ 3 * (sq mu * sq (u (n + 1))
          + sq C * sq (u n)
          + sq gamma * sq (cube (u (n + 1)))) :=
  _root_.LeanPool.DiscreteSoliton.recurrence_tail_step_bound

public theorem norm_energy_identity_dimer_challenge :
    ∀ {C gamma mu u v : Rat}, dimerEq C gamma mu u v →
      mu * normSq2 u v
          = -2 * C * (u * v) + gamma * quartic2 u v
        ∧ mu * normSq2 u v
          = 2 * hamDimer C gamma u v
            + (gamma / 2) * quartic2 u v
        ∧ hamDimer C gamma u v
          = (mu * normSq2 u v) / 2
            - (gamma / 4) * quartic2 u v :=
  _root_.LeanPool.DiscreteSoliton.norm_energy_identity_dimer

public theorem finite_chain_identity_challenge :
    ∀ {C gamma mu : Rat}, ∀ {u : Nat -> Rat}, statEq C gamma mu u →
      ∀ N, mu * normUpTo (fun n => u (n + 1)) N
        = -C * (bondUpTo u N
            + bondUpTo (fun n => u (n + 1)) N)
          + gamma * quarticUpTo (fun n => u (n + 1)) N :=
  _root_.LeanPool.DiscreteSoliton.finite_chain_identity

public theorem prescribed_profile_energy_difference_challenge :
    ∀ {C gamma weight : Rat}, 0 < weight →
      siteWeightEnergy gamma (2 * weight) - bondWeightEnergy C gamma weight
          = weight * (C + gamma * weight / 2)
        ∧ (0 < C → 0 ≤ gamma →
            bondWeightEnergy C gamma weight < siteWeightEnergy gamma (2 * weight))
        ∧ (bondWeightEnergy C gamma weight < siteWeightEnergy gamma (2 * weight)
            ↔ -2 * C < gamma * weight)
        ∧ (siteWeightEnergy gamma (2 * weight) = bondWeightEnergy C gamma weight
            ↔ gamma * weight = -2 * C) :=
  _root_.LeanPool.DiscreteSoliton.prescribed_profile_energy_difference

public theorem nonzero_site_profile_not_stationary_challenge :
    ∀ {C gamma mu A : Rat}, C ≠ 0 → A ≠ 0 →
      ¬ dimerEq C gamma mu A 0 :=
  _root_.LeanPool.DiscreteSoliton.nonzero_site_profile_not_stationary

public theorem stability_slope_criterion_challenge :
    ∀ {C gamma mu1 mu2 : Rat}, gamma ≠ 0 →
      gamma * (branchNorm C gamma mu2
          - branchNorm C gamma mu1)
          = 2 * (mu2 - mu1)
        ∧ (0 < gamma -> mu1 < mu2 ->
            branchNorm C gamma mu1
              < branchNorm C gamma mu2)
        ∧ (gamma < 0 -> mu1 < mu2 ->
            branchNorm C gamma mu2
              < branchNorm C gamma mu1)
        ∧ (mu1 ≠ mu2 ->
            (branchNorm C gamma mu2
              - branchNorm C gamma mu1) / (mu2 - mu1)
            = 2 / gamma) :=
  _root_.LeanPool.DiscreteSoliton.stability_slope_criterion
