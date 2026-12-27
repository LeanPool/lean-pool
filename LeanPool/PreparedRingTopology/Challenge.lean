/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedRingTopology.Falsification

challenge_pair PreparedRingTopology

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-! Challenge statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Submission only in proof terms. -/

public theorem ring_energy_decomposition_challenge (S0 kappa : Rat)
    (xs : List Rat) :
    ringEnergy S0 kappa xs
        = stabChainEnergy S0 kappa xs
          + ringClosing kappa xs
      ∧ ringEnergy S0 kappa []
        = stabChainEnergy S0 kappa []
      ∧ ringClosing kappa [] = 0
      ∧ (∀ x : Rat, ringClosing kappa [x] = 0
          ∧ ringEnergy S0 kappa [x]
            = stabChainEnergy S0 kappa [x])
      ∧ (∀ a b : Rat,
          ringEnergy S0 kappa [a, b]
            = stabChainEnergy S0 kappa [a, b]
              + stabBond kappa b a) := by
  sorry

public theorem ring_ge_open_eq_iff_challenge {kappa : Rat}
    (hk : 0 ≤ kappa) (S0 : Rat) (xs : List Rat) :
    stabChainEnergy S0 kappa xs ≤ ringEnergy S0 kappa xs
      ∧ (ringEnergy S0 kappa xs
            = stabChainEnergy S0 kappa xs
          ↔ kappa = 0 ∨ xs = []
            ∨ ∃ a, xs.head? = some a
                ∧ xs.getLast? = some a)
      ∧ (0 < kappa → xs ≠ [] →
          (ringEnergy S0 kappa xs
              = stabChainEnergy S0 kappa xs
            ↔ xs.head! = xs.getLast!)) := by
  sorry

public theorem uniform_ring_energy_challenge (S0 kappa y : Rat)
    (n : Nat) :
    ringClosing kappa (List.replicate n y) = 0
      ∧ ringEnergy S0 kappa (List.replicate n y)
        = stabChainEnergy S0 kappa
            (List.replicate n y)
      ∧ ringEnergy S0 kappa (List.replicate n y)
        = (n : Rat) * compF S0 y := by
  sorry

public theorem split_delta_factor_challenge (S0 y d : Rat) :
    splitDelta S0 y d
        = -2 * (d * d) * kappaCrit y d
      ∧ coupledDelta 0 S0 y d = splitDelta S0 y d
      ∧ splitDelta S0 361 d
        = -2 * (d * d) * kappaCrit 361 d
      ∧ kappaCrit 361 d
        = 1 / 4 - (d * d) ^ 2 / (4 * 19 ^ 8) := by
  sorry

public theorem two_block_profile_facts_challenge (d : Rat) (n : Nat) :
    (twoBlock d n).length = n + n
      ∧ stabSum (twoBlock d n)
        = ((n + n : Nat) : Rat) * 361
      ∧ stabDevSum 361 (twoBlock d n) = 0
      ∧ (n ≠ 0 → (twoBlock d n).head? = some (361 - d)
          ∧ (twoBlock d n).getLast? = some (361 + d))
      ∧ (361 - d) + (361 + d) = 2 * 361
      ∧ stabSum (List.replicate (n + n) 361)
        = stabSum (twoBlock d n) := by
  sorry

public theorem two_block_open_excess_challenge {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    openExcess S0 kappa d n
        = (n : Rat) * splitDelta S0 361 d
          + 2 * kappa * (d * d)
      ∧ openExcess S0 kappa d n
        = 2 * (d * d)
          * (kappa - (n : Rat) * kappaCrit 361 d)
      ∧ openExcess S0 kappa d n
        = 2 * (d * d) * (kappa - openCrit d n) := by
  sorry

public theorem two_block_ring_excess_challenge {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    ringExcess S0 kappa d n
        = (n : Rat) * splitDelta S0 361 d
          + 4 * kappa * (d * d)
      ∧ ringExcess S0 kappa d n
        = 2 * (d * d)
          * (2 * kappa - (n : Rat) * kappaCrit 361 d)
      ∧ ringExcess S0 kappa d n
        = 4 * (d * d) * (kappa - ringCrit d n) := by
  sorry

public theorem two_block_interface_count_challenge {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    stabCoupling kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ ringClosing kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ stabCoupling kappa (twoBlock d n)
          + ringClosing kappa (twoBlock d n)
        = 4 * kappa * (d * d)
      ∧ ringExcess S0 kappa d n
          - openExcess S0 kappa d n
        = 2 * kappa * (d * d)
      ∧ ringEnergy S0 kappa (twoBlock d n)
          - stabChainEnergy S0 kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ (0 ≤ kappa →
          openExcess S0 kappa d n
            ≤ ringExcess S0 kappa d n)
      ∧ (0 < kappa → d ≠ 0 →
          openExcess S0 kappa d n
            < ringExcess S0 kappa d n) := by
  sorry

public theorem open_threshold_trichotomy_challenge {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0) :
    (openExcess S0 kappa d n < 0
        ↔ kappa < openCrit d n)
      ∧ (openExcess S0 kappa d n = 0
        ↔ kappa = openCrit d n)
      ∧ (0 < openExcess S0 kappa d n
        ↔ openCrit d n < kappa)
      ∧ (openExcess S0 kappa d n ≤ 0
        ↔ kappa ≤ openCrit d n)
      ∧ openCrit d n = (n : Rat) * kappaCrit 361 d := by
  sorry

public theorem ring_threshold_trichotomy_challenge {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0) :
    (ringExcess S0 kappa d n < 0
        ↔ kappa < ringCrit d n)
      ∧ (ringExcess S0 kappa d n = 0
        ↔ kappa = ringCrit d n)
      ∧ (0 < ringExcess S0 kappa d n
        ↔ ringCrit d n < kappa)
      ∧ (ringExcess S0 kappa d n ≤ 0
        ↔ kappa ≤ ringCrit d n)
      ∧ ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2
      ∧ 2 * ringCrit d n = openCrit d n := by
  sorry

public theorem topology_flip_interval_challenge {S0 d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0)
    (hkc : 0 < kappaCrit 361 d) :
    ringCrit d n < openCrit d n
      ∧ (∃ kappa : Rat, ringCrit d n ≤ kappa
          ∧ kappa < openCrit d n
          ∧ openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0)
      ∧ (∀ kappa : Rat, ringCrit d n ≤ kappa →
          kappa < openCrit d n →
          openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0
          ∧ 0 ≤ ringExcess S0 kappa d n)
      ∧ openExcess S0 (ringCrit d n) d n < 0
      ∧ ringExcess S0 (ringCrit d n) d n = 0
      ∧ openCrit d n - ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2 := by
  sorry

public theorem topology_flip_184_challenge (S0 : Rat) {n : Nat}
    (hn : n ≠ 0) :
    23 / 100 < kappaCrit 361 184
      ∧ kappaCrit 361 184 < 47 / 200
      ∧ 0 < kappaCrit 361 184
      ∧ ringCrit 184 n < openCrit 184 n
      ∧ 23 * (n : Rat) / 200 < ringCrit 184 n
      ∧ openCrit 184 n < 47 * (n : Rat) / 200
      ∧ openExcess S0 (ringCrit 184 n) 184 n < 0
      ∧ ringExcess S0 (ringCrit 184 n) 184 n = 0
      ∧ (∀ kappa : Rat, ringCrit 184 n ≤ kappa →
          kappa < openCrit 184 n →
          openExcess S0 kappa 184 n < 0
          ∧ ¬ ringExcess S0 kappa 184 n < 0)
      ∧ 361 - 184 = 177 ∧ 361 + 184 = (545 : Rat) := by
  sorry

public theorem ring_critical_coupling_linear_challenge {d : Rat}
    (hkc : 0 < kappaCrit 361 d) :
    (∀ n : Nat, ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2
      ∧ openCrit d n = (n : Rat) * kappaCrit 361 d
      ∧ 2 * ringCrit d n = openCrit d n)
      ∧ (∀ n : Nat, ringCrit d (n + 1) - ringCrit d n
          = kappaCrit 361 d / 2
        ∧ openCrit d (n + 1) - openCrit d n
          = kappaCrit 361 d)
      ∧ (∀ m n : Nat, m < n →
          ringCrit d m < ringCrit d n
          ∧ openCrit d m < openCrit d n)
      ∧ (∀ K : Rat, ∃ n : Nat, n ≠ 0
          ∧ K < ringCrit d n ∧ K < openCrit d n)
      ∧ ringCrit d 1 = kappaCrit 361 d / 2
      ∧ openCrit d 1 = kappaCrit 361 d := by
  sorry

public theorem per_site_interface_cost_challenge {S0 kappa d : Rat}
    (hk : 0 ≤ kappa) :
    (∀ n : Nat, n ≠ 0 →
        4 * kappa * (d * d) / (((n + n : Nat)) : Rat)
          = 2 * kappa * (d * d) / (n : Rat)
        ∧ ringExcess S0 kappa d n
            / (((n + n : Nat)) : Rat)
          = splitDelta S0 361 d / 2
            + 2 * kappa * (d * d) / (n : Rat))
      ∧ (∀ eps : Rat, 0 < eps → ∃ N : Nat, N ≠ 0
          ∧ ∀ n : Nat, N ≤ n →
            0 ≤ 4 * kappa * (d * d)
                / (((n + n : Nat)) : Rat)
            ∧ 4 * kappa * (d * d)
                / (((n + n : Nat)) : Rat) < eps
            ∧ splitDelta S0 361 d / 2
                ≤ ringExcess S0 kappa d n
                  / (((n + n : Nat)) : Rat)
            ∧ ringExcess S0 kappa d n
                / (((n + n : Nat)) : Rat)
              < splitDelta S0 361 d / 2 + eps) := by
  sorry

public theorem uniform_ring_minimizer_challenge {S0 kappa y s : Rat}
    {xs : List Rat} (hk : 0 ≤ kappa)
    (hsupp : ∀ x ∈ xs,
      compF S0 y + s * (x - y) ≤ compF S0 x)
    (hmean : stabDevSum y xs = 0) :
    ringEnergy S0 kappa (List.replicate xs.length y)
        ≤ ringEnergy S0 kappa xs
      ∧ (0 < kappa → (∃ a ∈ xs, ∃ b ∈ xs, a ≠ b) →
          ringEnergy S0 kappa
              (List.replicate xs.length y)
            < ringEnergy S0 kappa xs)
      ∧ (0 < kappa → xs ≠ [] →
          ringEnergy S0 kappa xs
            ≤ ringEnergy S0 kappa
                (List.replicate xs.length y) →
          ∀ x ∈ xs, x = y)
      ∧ ringEnergy S0 kappa
            (List.replicate xs.length y)
          = (xs.length : Rat) * compF S0 y := by
  sorry

public theorem four_site_coarsening_challenge (S0 kappa d : Rat) :
    stabLocal S0 [361 - d, 361 + d, 361 - d, 361 + d]
        = stabLocal S0 [361 - d, 361 - d, 361 + d, 361 + d]
      ∧ stabSum [361 - d, 361 + d, 361 - d, 361 + d]
        = stabSum [361 - d, 361 - d, 361 + d, 361 + d]
      ∧ stabCoupling kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          = 6 * kappa * (d * d)
      ∧ stabCoupling kappa
            [361 - d, 361 - d, 361 + d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringClosing kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringClosing kappa
            [361 - d, 361 - d, 361 + d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringEnergy S0 kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          - ringEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
        = 4 * kappa * (d * d)
      ∧ stabChainEnergy S0 kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          - stabChainEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
        = 4 * kappa * (d * d)
      ∧ (0 < kappa → d ≠ 0 →
          ringEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
            < ringEnergy S0 kappa
                [361 - d, 361 + d, 361 - d, 361 + d])
      ∧ [361 - d, 361 - d, 361 + d, 361 + d]
          = twoBlock d 2 := by
  sorry

public theorem step_ring_energy_general_challenge {S0 kappa a b : Rat}
    {n m : Nat} (hn : n ≠ 0) (hm : m ≠ 0) :
    ringClosing kappa (stabStepProfile a b n m)
        = stabBond kappa a b
      ∧ stabChainEnergy S0 kappa
            (stabStepProfile a b n m)
          = (n : Rat) * compF S0 a
            + (m : Rat) * compF S0 b
            + stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          = (n : Rat) * compF S0 a
            + (m : Rat) * compF S0 b
            + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - ringEnergy S0 kappa
              (List.replicate (n + m) a)
        = (m : Rat) * (compF S0 b - compF S0 a)
          + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - ringEnergy S0 kappa
              (List.replicate (n + m) b)
        = (n : Rat) * (compF S0 a - compF S0 b)
          + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - stabChainEnergy S0 kappa
              (stabStepProfile a b n m)
        = stabBond kappa a b := by
  sorry

public theorem admissible_regimes_challenge (S0 : Rat) :
    (∀ kappa : Rat, ∀ n : Nat, n ≠ 0 →
        openExcess S0 kappa 0 n = 0
        ∧ ringExcess S0 kappa 0 n = 0
        ∧ ¬ openExcess S0 kappa 0 n < 0
        ∧ ¬ ringExcess S0 kappa 0 n < 0)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          kappaCrit 361 d ≤ 0 → 0 ≤ kappa →
          0 ≤ openExcess S0 kappa d n
          ∧ 0 ≤ ringExcess S0 kappa d n
          ∧ ¬ openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0)
      ∧ (∀ d : Rat, ∀ n : Nat, n ≠ 0 →
          ringExcess S0 0 d n = openExcess S0 0 d n
          ∧ ringExcess S0 0 d n
            = (n : Rat) * splitDelta S0 361 d)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          kappa < 0 →
          ringExcess S0 kappa d n
            < openExcess S0 kappa d n
          ∧ ringClosing kappa (twoBlock d n) < 0
          ∧ ringEnergy S0 kappa (twoBlock d n)
            < stabChainEnergy S0 kappa (twoBlock d n)) := by
  sorry

public theorem falsification_criteria_challenge (S0 : Rat) :
    (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
        ringExcess S0 kappa d n < 0 →
        kappa < ringCrit d n)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          ¬ openExcess S0 kappa d n < 0 →
          openCrit d n ≤ kappa)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          0 ≤ kappa →
          ¬ (ringExcess S0 kappa d n < 0
            ∧ ¬ openExcess S0 kappa d n < 0))
      ∧ (∀ d : Rat, ∀ n : Nat, n ≠ 0 →
          ringCrit d n < openCrit d n →
          0 < kappaCrit 361 d)
      ∧ (∀ d : Rat, ∀ n : Nat,
          kappaCrit 361 d ≤ 0 →
          openCrit d n ≤ ringCrit d n)
      ∧ (∀ kappa d : Rat, d ≠ 0 →
          ringEnergy S0 kappa
              [361 - d, 361 + d, 361 - d, 361 + d]
            ≤ ringEnergy S0 kappa
                [361 - d, 361 - d, 361 + d, 361 + d] →
          kappa ≤ 0)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          ringCrit d n ≤ kappa →
          0 ≤ ringExcess S0 kappa d n)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          0 ≤ kappa → kappa < ringCrit d n →
          openExcess S0 kappa d n < 0
          ∧ ringExcess S0 kappa d n < 0) := by
  sorry

public theorem capstone_prepared_ring_topology_challenge (S0 : Rat)
    {n : Nat} (hn : n ≠ 0) :
    (∀ kappa : Rat, ∀ xs : List Rat,
        ringEnergy S0 kappa xs
          = stabChainEnergy S0 kappa xs
            + ringClosing kappa xs)
      ∧ (∀ kappa d : Rat,
          openExcess S0 kappa d n
            = (n : Rat) * splitDelta S0 361 d
              + 2 * kappa * (d * d)
          ∧ ringExcess S0 kappa d n
            = (n : Rat) * splitDelta S0 361 d
              + 4 * kappa * (d * d)
          ∧ ringExcess S0 kappa d n
              - openExcess S0 kappa d n
            = 2 * kappa * (d * d))
      ∧ (∀ d : Rat, 2 * ringCrit d n = openCrit d n
          ∧ ringCrit d n
            = (n : Rat) * kappaCrit 361 d / 2)
      ∧ 23 / 100 < kappaCrit 361 184
      ∧ kappaCrit 361 184 < 47 / 200
      ∧ ringCrit 184 n < openCrit 184 n
      ∧ openExcess S0 (ringCrit 184 n) 184 n < 0
      ∧ ringExcess S0 (ringCrit 184 n) 184 n = 0
      ∧ (∀ kappa : Rat, ringCrit 184 n ≤ kappa →
          kappa < openCrit 184 n →
          openExcess S0 kappa 184 n < 0
          ∧ ¬ ringExcess S0 kappa 184 n < 0)
      ∧ (∀ K : Rat, ∃ m : Nat, m ≠ 0
          ∧ K < ringCrit 184 m)
      ∧ (∀ kappa d eps : Rat, 0 ≤ kappa → 0 < eps →
          ∃ N : Nat, N ≠ 0 ∧ ∀ m : Nat, N ≤ m →
            4 * kappa * (d * d)
                / (((m + m : Nat)) : Rat) < eps)
      ∧ (∀ kappa d : Rat,
          ringEnergy S0 kappa
              [361 - d, 361 + d, 361 - d, 361 + d]
            - ringEnergy S0 kappa
                [361 - d, 361 - d, 361 + d, 361 + d]
          = 4 * kappa * (d * d))
      ∧ (∀ kappa d : Rat, d ≠ 0 → 0 ≤ kappa →
          ¬ (ringExcess S0 kappa d n < 0
            ∧ ¬ openExcess S0 kappa d n < 0)) := by
  sorry

end

end LeanPool.PreparedRingTopology
