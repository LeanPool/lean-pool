/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.WignerMassCompanion.Basic
public import LeanPool.WignerMassCompanion.Weights
public import LeanPool.WignerMassCompanion.Tradeoff
public import LeanPool.WignerMassCompanion.Infimum
public import LeanPool.WignerMassCompanion.Mixtures

namespace LeanPool.WignerMassCompanion

challenge_pair

theorem abs_parity_le_mass :
    ∀ {w : Nat → Rat} {n : Nat} (_h : NonnegOn w n),
    absRat (parityProxy w n) ≤ mass w n
    := LeanPool.WignerMassCompanion.abs_parity_le_mass

theorem oddWeight_le_mean :
    ∀ {w : Nat → Rat} {n : Nat} (_h : NonnegOn w n),
    oddWeight w n ≤ meanPhoton w n
    := LeanPool.WignerMassCompanion.oddWeight_le_mean

theorem origin_proxy_cannot_reach_mass_above_one :
    ∀ {w : Nat → Rat} {n : Nat} (_h : Normalized w n)
    {M : Rat} (_hM : 1 < M),
    absRat (parityProxy w n) < M
    := LeanPool.WignerMassCompanion.origin_proxy_cannot_reach_mass_above_one

theorem negative_parity_requires_mean_gt_half :
    ∀ {w : Nat → Rat} {n : Nat} (_h : Normalized w n)
    (_hneg : parityProxy w n < 0),
    1 / 2 < meanPhoton w n
    := LeanPool.WignerMassCompanion.negative_parity_requires_mean_gt_half

theorem parity_deficit_tradeoff :
    ∀ {w : Nat → Rat} {n : Nat} (_h : Normalized w n)
    {c : Rat} (_hc : parityProxy w n ≤ -c),
    (1 + c) / 2 ≤ meanPhoton w n
    := LeanPool.WignerMassCompanion.parity_deficit_tradeoff

theorem deficit_bound_attained_level_one :
    ∀ {c : Rat} (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1),
    ∃ w n, Normalized w n ∧ parityProxy w n = -c
      ∧ meanPhoton w n = (1 + c) / 2
    := LeanPool.WignerMassCompanion.deficit_bound_attained_level_one

theorem even_level_parity_blind :
    ∀ {j : Nat} {eps : Rat}
    (_h0 : 0 ≤ eps) (_h1 : eps ≤ 1),
    Normalized (twoLevel (2 * j + 2) eps) (2 * j + 3)
      ∧ parityProxy (twoLevel (2 * j + 2) eps) (2 * j + 3) = 1
      ∧ meanPhoton (twoLevel (2 * j + 2) eps) (2 * j + 3)
          = ((2 * j + 2 : Nat) : Rat) * eps
    := LeanPool.WignerMassCompanion.even_level_parity_blind

theorem tail_markov_bound :
    ∀ {w : Nat → Rat} {m n : Nat}
    (_hmn : m ≤ n) (_h : NonnegOn w n),
    (m : Rat) * tailWeight w m n ≤ meanPhoton w n
    := LeanPool.WignerMassCompanion.tail_markov_bound

theorem truncation_parity_error_le_tail :
    ∀ {w : Nat → Rat} {m n : Nat}
    (_hmn : m ≤ n) (_h : NonnegOn w n),
    absRat (parityProxy w n - parityProxy w m)
      ≤ tailWeight w m n
    := LeanPool.WignerMassCompanion.truncation_parity_error_le_tail

theorem scaling_ratios_invariant :
    ∀ {c : Rat} (_hc : c ≠ 0)
    (w : Nat → Rat) (n : Nat),
    meanPhoton (scaleWeights c w) n
        / mass (scaleWeights c w) n
      = meanPhoton w n / mass w n
    ∧ parityProxy (scaleWeights c w) n
        / mass (scaleWeights c w) n
      = parityProxy w n / mass w n
    := LeanPool.WignerMassCompanion.scaling_ratios_invariant

theorem mixture_linearity :
    ∀ (t : Rat) (w v : Nat → Rat) (n : Nat),
    mass (mixWeights t w v) n
        = (1 - t) * mass w n + t * mass v n
      ∧ meanPhoton (mixWeights t w v) n
        = (1 - t) * meanPhoton w n + t * meanPhoton v n
      ∧ parityProxy (mixWeights t w v) n
        = (1 - t) * parityProxy w n
          + t * parityProxy v n
    := LeanPool.WignerMassCompanion.mixture_linearity

theorem mixture_between_endpoints :
    ∀ {t : Rat} (_ht0 : 0 ≤ t)
    (_ht1 : t ≤ 1) (w v : Nat → Rat) (n : Nat),
    ((meanPhoton w n
        ≤ meanPhoton (mixWeights t w v) n
        ∧ meanPhoton (mixWeights t w v) n
          ≤ meanPhoton v n)
      ∨ (meanPhoton v n
        ≤ meanPhoton (mixWeights t w v) n
        ∧ meanPhoton (mixWeights t w v) n
          ≤ meanPhoton w n))
    ∧ ((parityProxy w n
        ≤ parityProxy (mixWeights t w v) n
        ∧ parityProxy (mixWeights t w v) n
          ≤ parityProxy v n)
      ∨ (parityProxy v n
        ≤ parityProxy (mixWeights t w v) n
        ∧ parityProxy (mixWeights t w v) n
          ≤ parityProxy w n))
    := LeanPool.WignerMassCompanion.mixture_between_endpoints

theorem infimum_epsilon_characterization :
    ∀ {S : Rat → Prop} {L : Rat},
    IsInfimumRat S L ↔ LowerBoundRat S L
      ∧ ∀ eps : Rat, 0 < eps →
          ∃ x, S x ∧ x < L + eps
    := LeanPool.WignerMassCompanion.infimum_epsilon_characterization

theorem negative_parity_infimum_not_attained :
    IsInfimumRat negativeParityMeans (1 / 2)
      ∧ ¬ HasMinimumRat negativeParityMeans
    := LeanPool.WignerMassCompanion.negative_parity_infimum_not_attained

theorem capstone_finite_proxy_limits :
    ∀ {c : Rat}
    (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1),
    (∀ w n, Normalized w n → ∀ M : Rat, 1 < M →
        absRat (parityProxy w n) < M)
      ∧ (∀ w n, Normalized w n →
          parityProxy w n ≤ -c →
          (1 + c) / 2 ≤ meanPhoton w n)
      ∧ (∃ w n, Normalized w n ∧ parityProxy w n = -c
          ∧ meanPhoton w n = (1 + c) / 2)
      ∧ (IsInfimumRat negativeParityMeans (1 / 2)
          ∧ ¬ HasMinimumRat negativeParityMeans)
      ∧ (∀ w n, Normalized w n →
          meanPhoton w n ≤ 1 / 10 →
          4 / 5 ≤ parityProxy w n)
      ∧ (∀ (w : Nat → Rat) (m n : Nat), m ≤ n →
          NonnegOn w n →
          (m : Rat) * tailWeight w m n ≤ meanPhoton w n)
      ∧ (∀ (t : Rat) (w v : Nat → Rat) (n : Nat),
          mass (mixWeights t w v) n
            = (1 - t) * mass w n + t * mass v n
          ∧ meanPhoton (mixWeights t w v) n
            = (1 - t) * meanPhoton w n
              + t * meanPhoton v n
          ∧ parityProxy (mixWeights t w v) n
            = (1 - t) * parityProxy w n
              + t * parityProxy v n)
    := LeanPool.WignerMassCompanion.capstone_finite_proxy_limits

end LeanPool.WignerMassCompanion
