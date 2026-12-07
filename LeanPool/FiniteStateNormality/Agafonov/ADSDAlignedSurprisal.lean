/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockCapitalScore
public import LeanPool.FiniteStateNormality.Agafonov.BlockEntropy
public import LeanPool.FiniteStateNormality.Agafonov.WeightedTransition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Aligned empirical surprisal

The reference log probability of a finite sequence of complete aligned
blocks equals the sum of their block log probabilities. Reindexing by
empirical counts identifies the negative log probability with KL plus
Shannon entropy.

Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, p. 9.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

/-- Log probability of an arbitrary number of consecutive aligned blocks
is their sum of log probabilities.
Huang–Lutz–Mayordomo–Stull, Theorem V.2, aligned-prefix expansion. -/
theorem aligned_prefix_log_wordMass {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport)
    (S : ℕ → Fin b) (k m : ℕ) :
    Real.log (α.wordMass (prefixList S (m * k))) =
      ∑ i ∈ Finset.range m,
        Real.log (α.wordMass
          (prefixList (fun j => S (i * k + j)) k)) := by
  induction m with
  | zero =>
      simp only [Nat.zero_mul, prefix_zero,
        LetterDistribution.wordMass_nil, Real.log_one,
        Finset.sum_range_zero]
  | succ m ih =>
      have hlen : (m + 1) * k = m * k + k := Nat.succ_mul m k
      have hsplit :
          prefixList S ((m + 1) * k) =
            prefixList S (m * k) ++
              prefixList (fun j => S (m * k + j)) k := by
        rw [hlen]
        exact prefix_add S (m * k) k
      calc
        Real.log (α.wordMass (prefixList S ((m + 1) * k))) =
            Real.log
              (α.wordMass (prefixList S (m * k)) *
                α.wordMass (prefixList (fun j => S (m * k + j)) k)) := by
                  rw [hsplit, LetterDistribution.wordMass_append]
        _ = Real.log (α.wordMass (prefixList S (m * k))) +
              Real.log (α.wordMass
                (prefixList (fun j => S (m * k + j)) k)) :=
          Real.log_mul
            (ne_of_gt (α.wordMass_pos hα (prefixList S (m * k))))
            (ne_of_gt (α.wordMass_pos hα
              (prefixList (fun j => S (m * k + j)) k)))
        _ = ∑ i ∈ Finset.range (m + 1),
              Real.log (α.wordMass
                (prefixList (fun j => S (i * k + j)) k)) := by
          rw [Finset.sum_range_succ, ← ih]

/-- The aligned block log sum is the word-count weighted log sum.
Huang–Lutz–Mayordomo–Stull, Theorem V.2, empirical block counts. -/
theorem aligned_log_sum_eq_counts {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) (k n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      Real.log (α.wordMass
        (prefixList (fun j => S (i * k + j)) k))) =
      ∑ w : Fin k → Fin b,
        (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) *
          Real.log (α.wordMass (List.ofFn w)) := by
  have h := sampledWindowSum_eq_counts S k 0 k (n + 1)
    (fun w => Real.log (α.wordMass w))
  simpa only [Nat.zero_add] using h

private theorem adsd_empirical_entropy_count_formula {b : ℕ}
    (S : ℕ → Fin b) (k n : ℕ) :
    (empiricalBlockLaw S k n).entropyBits =
      -(∑ w : Fin k → Fin b,
        ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
            (n + 1 : ℝ)) *
          Real.log
            ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
              (n + 1 : ℝ))) / Real.log 2 := by
  have hsum :
      (∑ i : Fin (Fintype.card (Fin k → Fin b)),
        (empiricalBlockLaw S k n).prob i *
          Real.log ((empiricalBlockLaw S k n).prob i)) =
        ∑ w : Fin k → Fin b,
          ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
              (n + 1 : ℝ)) *
            Real.log
              ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
                (n + 1 : ℝ)) := by
    simpa only [empiricalBlockLaw, Equiv.symm_apply_apply] using
      (blockWordEquiv b k).sum_comp
        (fun w : Fin k → Fin b =>
          ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
              (n + 1 : ℝ)) *
            Real.log
              ((stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) /
                (n + 1 : ℝ)))
  change
    -(∑ i : Fin (Fintype.card (Fin k → Fin b)),
      (empiricalBlockLaw S k n).prob i *
        Real.log ((empiricalBlockLaw S k n).prob i)) / Real.log 2 = _
  rw [hsum]

private theorem adsd_cross_entropy_point
    (p a : ℝ) (ha : 0 < a) :
    p * Real.log (p / a) - p * Real.log p =
      -(p * Real.log a) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Real.log_div hp (ne_of_gt ha)]
    ring

/-- The reference surprisal of the first n+1 aligned blocks is the block
count times empirical KL divergence plus empirical Shannon entropy.
Huang–Lutz–Mayordomo–Stull, ADSD-TIT, Theorem V.2, p. 9. -/
theorem ADSD_empirical_surprisal_identity {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport)
    (S : ℕ → Fin b) (k : ℕ) (n : ℕ) :
    - Real.log (α.wordMass (prefixList S ((n + 1) * k))) =
      (n + 1 : ℝ) * Real.log 2 *
        ((blockKL S α k n).toReal +
          (empiricalBlockLaw S k n).entropyBits) := by
  let P : (Fin k → Fin b) → ℝ := fun w =>
    (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) / (n + 1 : ℝ)
  let A : (Fin k → Fin b) → ℝ := fun w =>
    α.wordMass (List.ofFn w)
  have hkl :
      (blockKL S α k n).toReal =
        (∑ w : Fin k → Fin b,
          P w * Real.log (P w / A w)) / Real.log 2 := by
    simpa only [P, A] using
      blockKL_finite_value S α k n
        (blockKL_ne_top_of_fullSupport S α hα k n)
  have hent :
      (empiricalBlockLaw S k n).entropyBits =
        -(∑ w : Fin k → Fin b,
          P w * Real.log (P w)) / Real.log 2 := by
    simpa only [P] using adsd_empirical_entropy_count_formula S k n
  have hpoint (w : Fin k → Fin b) :
      P w * Real.log (P w / A w) -
          P w * Real.log (P w) =
        -(P w * Real.log (A w)) :=
    adsd_cross_entropy_point (P w) (A w)
      (α.wordMass_pos hα (List.ofFn w))
  have hsub :
      (∑ w : Fin k → Fin b, P w * Real.log (P w / A w)) -
        (∑ w : Fin k → Fin b, P w * Real.log (P w)) =
      -(∑ w : Fin k → Fin b, P w * Real.log (A w)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun w _ => hpoint w)
  have hcross :
      (blockKL S α k n).toReal +
          (empiricalBlockLaw S k n).entropyBits =
        -(∑ w : Fin k → Fin b, P w * Real.log (A w)) / Real.log 2 := by
    calc
      _ = ((∑ w : Fin k → Fin b, P w * Real.log (P w / A w)) -
            (∑ w : Fin k → Fin b, P w * Real.log (P w))) /
              Real.log 2 := by
            rw [hkl, hent]
            ring
      _ = -(∑ w : Fin k → Fin b, P w * Real.log (A w)) /
            Real.log 2 := by
          rw [hsub]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hl : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hcount (w : Fin k → Fin b) :
      (n + 1 : ℝ) * (P w * Real.log (A w)) =
        (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) *
          Real.log (A w) := by
    dsimp [P]
    field_simp [hn]
  have hscaled :
      (n + 1 : ℝ) * Real.log 2 *
        ((blockKL S α k n).toReal +
          (empiricalBlockLaw S k n).entropyBits) =
        -(∑ w : Fin k → Fin b,
          (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) *
            Real.log (A w)) := by
    rw [hcross]
    calc
      (n + 1 : ℝ) * Real.log 2 *
          (-(∑ w : Fin k → Fin b,
              P w * Real.log (A w)) / Real.log 2) =
        -((n + 1 : ℝ) *
          (∑ w : Fin k → Fin b, P w * Real.log (A w))) := by
            field_simp [hl]
      _ = -(∑ w : Fin k → Fin b,
            (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) *
              Real.log (A w)) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun w _ => hcount w)
  calc
    -Real.log (α.wordMass (prefixList S ((n + 1) * k))) =
        -(∑ i ∈ Finset.range (n + 1),
          Real.log
            (α.wordMass
              (prefixList (fun j => S (i * k + j)) k))) := by
            rw [aligned_prefix_log_wordMass α hα S k (n + 1)]
    _ = -(∑ w : Fin k → Fin b,
          (stepBlockCount S (List.ofFn w) k 0 (n + 1) : ℝ) *
            Real.log (A w)) := by
          rw [aligned_log_sum_eq_counts α S k n]
    _ = (n + 1 : ℝ) * Real.log 2 *
          ((blockKL S α k n).toReal +
            (empiricalBlockLaw S k n).entropyBits) :=
      hscaled.symm

end Agafonov
