/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.DiscreteSoliton.Basic
public import LeanPool.DiscreteSoliton.Stationary
public import LeanPool.DiscreteSoliton.Tail
public import LeanPool.DiscreteSoliton.Energy
public import LeanPool.DiscreteSoliton.Falsification

namespace LeanPool.DiscreteSoliton

challenge_pair

theorem amplitude_width_sym_challenge {C gamma mu A : Rat}
    (hA : A ≠ 0) (hgamma : gamma ≠ 0)
    (h : dimerEq C gamma mu A A) :
    gamma * sq A = mu + C
      ∧ sq A = symSq C gamma mu
      ∧ (∀ C2 s2 : Rat, gamma * s2 = mu + C2 ->
          gamma * (s2 - sq A) = C2 - C) := by
  apply amplitude_width_sym <;> assumption

theorem antisym_branch_challenge {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A (-A)) :
    gamma * sq A = mu - C
      ∧ (∀ muS : Rat, gamma * sq A = muS + C ->
          mu - muS = 2 * C)
      ∧ (0 < C -> ∀ muS : Rat,
          gamma * sq A = muS + C -> muS < mu) := by
  apply antisym_branch <;> assumption

theorem focusing_existence_regime_challenge {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    (∃ s : Rat, 0 < s ∧ gamma * s = mu + C)
      ↔ (0 < gamma ∧ -C < mu)
        ∨ (gamma < 0 ∧ mu < -C) := by
  apply focusing_existence_regime <;> assumption

theorem asymmetric_dimer_characterization_challenge
    {C gamma mu u v : Rat}
    (huv : u ≠ v) (hsum : u + v ≠ 0)
    (h : dimerEq C gamma mu u v) :
    gamma * (u * v) = -C
      ∧ gamma * (sq u + sq v) = mu
      ∧ gamma * sq (u - v) = mu + 2 * C
      ∧ gamma * sq (u + v) = mu - 2 * C
      ∧ (0 < C -> 0 < gamma ->
          u * v < 0 ∧ 0 < mu ∧ 2 * C < mu) := by
  apply asymmetric_dimer_characterization <;> assumption

theorem geometric_tail_linear_challenge {C mu A r : Rat}
    (hA : A ≠ 0) (hr : r ≠ 0) :
    linEq C mu (geom A r)
      ↔ mu * r = -C * (1 + sq r) := by
  apply geometric_tail_linear <;> assumption

theorem tail_band_exclusion_challenge {C mu r : Rat}
    (hC : 0 < C)
    (hrel : mu * r = -C * (1 + sq r)) :
    (0 < r -> r < 1 -> mu < -2 * C)
      ∧ (-1 < r -> r < 0 -> 2 * C < mu)
      ∧ (r = 1 -> mu = -2 * C)
      ∧ (r = -1 -> mu = 2 * C) := by
  apply tail_band_exclusion <;> assumption

theorem nonlinear_geometric_obstruction_challenge
    {C gamma mu A r : Rat}
    (hgamma : gamma ≠ 0) (hA : A ≠ 0) (hr : r ≠ 0)
    (hr2 : sq r ≠ 1) :
    ¬ statEq C gamma mu (geom A r) := by
  apply nonlinear_geometric_obstruction <;> assumption

theorem tail_decay_induction_challenge {u : Nat -> Rat}
    {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hstep : ∀ n, sq (u (n + 1)) ≤ q * sq (u n)) :
    (∀ n, sq (u n) ≤ rpow q n * sq (u 0))
      ∧ (∀ N, normUpTo u N ≤ sq (u 0) * geomSum q N)
      ∧ (∀ N, (1 - q) * normUpTo u N ≤ sq (u 0)) := by
  apply tail_decay_induction <;> assumption

theorem recurrence_tail_step_bound_challenge
    {C gamma mu : Rat} {u : Nat -> Rat}
    (h : statEq C gamma mu u) (n : Nat) :
    sq C * sq (u (n + 2))
      ≤ 3 * (sq mu * sq (u (n + 1))
        + sq C * sq (u n)
        + sq gamma * sq (cube (u (n + 1)))) := by
  apply recurrence_tail_step_bound <;> assumption

theorem norm_energy_identity_dimer_challenge
    {C gamma mu u v : Rat}
    (h : dimerEq C gamma mu u v) :
    mu * normSq2 u v
        = -2 * C * (u * v) + gamma * quartic2 u v
      ∧ mu * normSq2 u v
        = 2 * hamDimer C gamma u v
          + (gamma / 2) * quartic2 u v
      ∧ hamDimer C gamma u v
        = (mu * normSq2 u v) / 2
          - (gamma / 4) * quartic2 u v := by
  apply norm_energy_identity_dimer <;> assumption

theorem finite_chain_identity_challenge
    {C gamma mu : Rat} {u : Nat -> Rat}
    (h : statEq C gamma mu u) :
    ∀ N, mu * normUpTo (fun n => u (n + 1)) N
      = -C * (bondUpTo u N
          + bondUpTo (fun n => u (n + 1)) N)
        + gamma * quarticUpTo (fun n => u (n + 1)) N := by
  apply finite_chain_identity <;> assumption

theorem peierls_pinning_difference_challenge
    {C gamma A B : Rat} (hB : B ≠ 0)
    (hnorm : sq A = 2 * sq B) :
    hamSite gamma A - hamBond C gamma B
        = sq B * (C + gamma * sq B / 2)
      ∧ (0 < C -> 0 ≤ gamma ->
          hamBond C gamma B < hamSite gamma A)
      ∧ (hamBond C gamma B < hamSite gamma A
          ↔ -2 * C < gamma * sq B)
      ∧ (hamSite gamma A = hamBond C gamma B
          ↔ gamma * sq B = -2 * C) := by
  apply peierls_pinning_difference <;> assumption

theorem stability_slope_criterion_challenge
    {C gamma mu1 mu2 : Rat} (hgamma : gamma ≠ 0) :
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
          = 2 / gamma) := by
  apply stability_slope_criterion <;> assumption

theorem falsification_criteria_challenge :
    (∀ C gamma mu A : Rat, gamma < 0 -> -C ≤ mu ->
        dimerEq C gamma mu A A -> A = 0)
      ∧ (∀ C gamma mu A r : Rat, gamma ≠ 0 -> A ≠ 0 ->
          r ≠ 0 -> sq r ≠ 1 ->
          ¬ statEq C gamma mu (geom A r))
      ∧ (∀ C mu r : Rat, 0 < C -> 0 < r -> r < 1 ->
          mu * r = -C * (1 + sq r) -> mu < -2 * C)
      ∧ (∀ C gamma mu u v : Rat, 0 < C -> 0 < gamma ->
          u ≠ v -> u + v ≠ 0 ->
          dimerEq C gamma mu u v -> 2 * C < mu)
      ∧ (∀ C gamma A B : Rat, B ≠ 0 ->
          sq A = 2 * sq B ->
          hamSite gamma A < hamBond C gamma B ->
          gamma * sq B < -2 * C)
      ∧ (∀ C gamma mu1 mu2 : Rat, gamma ≠ 0 ->
          0 < gamma -> mu1 < mu2 ->
          branchNorm C gamma mu1
            < branchNorm C gamma mu2) := by
  apply falsification_criteria <;> assumption

theorem capstone_discrete_soliton_challenge :
    (∀ C gamma mu A : Rat, A ≠ 0 ->
        dimerEq C gamma mu A A ->
        gamma * sq A = mu + C)
      ∧ (∀ C gamma mu : Rat, gamma ≠ 0 ->
          ((∃ s : Rat, 0 < s ∧ gamma * s = mu + C)
            ↔ (0 < gamma ∧ -C < mu)
              ∨ (gamma < 0 ∧ mu < -C)))
      ∧ (∀ C gamma mu u v : Rat, u ≠ v -> u + v ≠ 0 ->
          dimerEq C gamma mu u v ->
          gamma * (u * v) = -C
            ∧ gamma * (sq u + sq v) = mu)
      ∧ (∀ C mu r : Rat, 0 < C -> 0 < r -> r < 1 ->
          mu * r = -C * (1 + sq r) -> mu < -2 * C)
      ∧ (∀ C gamma mu A r : Rat, gamma ≠ 0 -> A ≠ 0 ->
          r ≠ 0 -> sq r ≠ 1 ->
          ¬ statEq C gamma mu (geom A r))
      ∧ (∀ (u : Nat -> Rat) (q : Rat), 0 ≤ q -> q ≤ 1 ->
          (∀ n, sq (u (n + 1)) ≤ q * sq (u n)) ->
          ∀ N, (1 - q) * normUpTo u N ≤ sq (u 0))
      ∧ (∀ C gamma mu u v : Rat,
          dimerEq C gamma mu u v ->
          mu * normSq2 u v
            = 2 * hamDimer C gamma u v
              + (gamma / 2) * quartic2 u v)
      ∧ (∀ C gamma A B : Rat, B ≠ 0 ->
          sq A = 2 * sq B ->
          hamSite gamma A - hamBond C gamma B
            = sq B * (C + gamma * sq B / 2))
      ∧ (∀ C gamma mu1 mu2 : Rat, gamma ≠ 0 ->
          gamma * (branchNorm C gamma mu2
            - branchNorm C gamma mu1)
            = 2 * (mu2 - mu1)) := by
  apply capstone_discrete_soliton <;> assumption

end LeanPool.DiscreteSoliton
