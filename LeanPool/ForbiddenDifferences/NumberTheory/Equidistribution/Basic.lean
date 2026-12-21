/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Equidistribution/Basic.lean
-/

public import LeanPool.ForbiddenDifferences.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Equidistribution and Well-Distribution Modulo One

This module develops the foundational definitions, permanence properties, and elementary
characterizations of equidistribution and well-distribution modulo one for real sequences, together
with nearest-integer infimum formulas for `Real.distInt` and Lipschitz bounds for the standard
additive character `CircleMethod.stdExp`:

- Infimum characterization of the nearest-integer distance `Real.distInt` (`Real.distInt_le_abs`,
  `Real.distInt_fract`, `Real.isLeast_abs_sub_int_distInt`, `Real.bddBelow_range_abs_sub_int`,
  `Real.distInt_eq_ciInf`) and fractional-part / nearest-integer estimates for
  `CircleMethod.stdExp` (`CircleMethod.stdExp_fract`, `CircleMethod.stdExp_half`,
  `CircleMethod.norm_stdExp_sub_stdExp_eq_norm_sub_one`, `CircleMethod.norm_stdExp_sub_one_le`,
  `CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt`,
  `CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt`).
- Equidistribution (`Real.IsEquidistributedModOne`) and well-distribution
  (`Real.IsWellDistributedModOne`) modulo one, accompanied by explicit boundedness and
  nonnegativity guards for the shift supremum (`Real.card_filter_fract_Icc_le`,
  `Real.div_card_filter_fract_Icc_nonneg`, `Real.div_card_filter_fract_Icc_le_one`,
  `Real.abs_div_card_filter_fract_Icc_sub_le`,
  `Real.bddAbove_range_abs_div_card_filter_fract_sub`,
  `Real.abs_div_card_filter_fract_sub_le_iSup`,
  `Real.iSup_abs_div_card_filter_fract_sub_nonneg`).
- Shift invariance (`Real.isEquidistributedModOne_shift_iff`,
  `Real.isWellDistributedModOne_shift_iff`), zero-indexed `Finset.range` and positive-shift
  characterizations (`Real.isEquidistributedModOne_iff_range`,
  `Real.isWellDistributedModOne_iff_range`, `Real.isWellDistributedModOne_iff_iSup_pos`),
  congruence modulo one, integer perturbations, zero-density invariance
  (`Real.IsEquidistributedModOne.congr_zero_density`,
  `Real.isEquidistributedModOne_congr_zero_density`), and negative witnesses from constant,
  finite-range, and periodic or eventually periodic fractional parts
  (`Real.not_isEquidistributedModOne_const`,
  `Real.not_isEquidistributedModOne_of_finite_range_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_eventually_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract_of_one_le`).

## Main declarations

- `Real.distInt_eq_ciInf`, `Real.isLeast_abs_sub_int_distInt`: infimum and minimum descriptions of
  `Real.distInt`.
- `CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt`,
  `CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt`: nearest-integer Lipschitz bounds for
  `CircleMethod.stdExp`.
- `Real.IsEquidistributedModOne`, `Real.IsWellDistributedModOne`: equidistribution and
  well-distribution of sequences `ℕ → ℝ` modulo one.
- `Real.bddAbove_range_abs_div_card_filter_fract_sub`,
  `Real.abs_div_card_filter_fract_sub_le_iSup`,
  `Real.iSup_abs_div_card_filter_fract_sub_nonneg`: explicit `⨆` guards on shifted discrepancies.
- `Real.isEquidistributedModOne_shift_iff`, `Real.isWellDistributedModOne_shift_iff`,
  `Real.isEquidistributedModOne_iff_range`, `Real.isWellDistributedModOne_iff_range`,
  `Real.isWellDistributedModOne_iff_iSup_pos`: index-shift and indexing equivalences.
- `Real.IsEquidistributedModOne.congr_zero_density`,
  `Real.isEquidistributedModOne_congr_zero_density`: invariance of equidistribution modulo one
  under zero-density modifications.
- `Real.not_isEquidistributedModOne_of_finite_range_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_eventually_periodic_fract`,
  `Real.not_isWellDistributedModOne_of_eventually_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract_of_one_le`,
  `Real.not_isWellDistributedModOne_of_periodic_fract_of_one_le`: obstructions to
  equidistribution and well-distribution modulo one.

## Source correspondence

- `sec:equidistribution-mod-one`, `subsec:equidist-basic`: module overview of equidistribution and
  well-distribution modulo one.
- `lem:std-exp-dist-int`: `Real.distInt_le_abs`, `Real.distInt_fract`,
  `Real.isLeast_abs_sub_int_distInt`, `Real.bddBelow_range_abs_sub_int`, `Real.distInt_eq_ciInf`,
  `CircleMethod.stdExp_fract`, `CircleMethod.stdExp_half`,
  `CircleMethod.norm_stdExp_sub_stdExp_eq_norm_sub_one`, `CircleMethod.norm_stdExp_sub_one_le`,
  `CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt`,
  `CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt`.
- `def:equidist-well-dist`: `Real.IsEquidistributedModOne`, `Real.isEquidistributedModOne_def`,
  `Real.isEquidistributedModOne_iff`, `Real.IsWellDistributedModOne`,
  `Real.isWellDistributedModOne_def`, `Real.isWellDistributedModOne_iff`,
  `Real.card_filter_fract_Icc_le`, `Real.div_card_filter_fract_Icc_nonneg`,
  `Real.div_card_filter_fract_Icc_le_one`, `Real.abs_div_card_filter_fract_Icc_sub_le`,
  `Real.bddAbove_range_abs_div_card_filter_fract_sub`,
  `Real.abs_div_card_filter_fract_sub_le_iSup`, `Real.iSup_abs_div_card_filter_fract_sub_nonneg`.
- `prop:equidist-permanence`: `Real.IsWellDistributedModOne.shift`,
  `Real.IsWellDistributedModOne.of_shift`, `Real.isWellDistributedModOne_shift_iff`,
  `Real.IsEquidistributedModOne.shift`, `Real.IsEquidistributedModOne.of_shift`,
  `Real.isEquidistributedModOne_shift_iff`,
  `Real.IsWellDistributedModOne.isEquidistributedModOne`,
  `Real.IsWellDistributedModOne.isEquidistributedModOne_shift`,
  `Real.isEquidistributedModOne_iff_range`, `Real.isWellDistributedModOne_iff_range`,
  `Real.isWellDistributedModOne_iff_iSup_pos`, `Real.IsEquidistributedModOne.congr`,
  `Real.isEquidistributedModOne_congr`, `Real.IsWellDistributedModOne.congr`,
  `Real.isWellDistributedModOne_congr`, `Real.isEquidistributedModOne_fract_iff`,
  `Real.isWellDistributedModOne_fract_iff`, `Real.isEquidistributedModOne_add_int_iff`,
  `Real.isWellDistributedModOne_add_int_iff`,
  `Real.IsEquidistributedModOne.congr_zero_density`,
  `Real.isEquidistributedModOne_congr_zero_density`, `Real.not_isEquidistributedModOne_const`,
  `Real.not_isWellDistributedModOne_const`, `Real.exists_not_isEquidistributedModOne`,
  `Real.exists_not_isWellDistributedModOne`,
  `Real.not_isEquidistributedModOne_of_finite_range_fract`,
  `Real.not_isWellDistributedModOne_of_finite_range_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract`,
  `Real.not_isWellDistributedModOne_of_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_eventually_periodic_fract`,
  `Real.not_isWellDistributedModOne_of_eventually_periodic_fract`,
  `Real.not_isEquidistributedModOne_of_periodic_fract_of_one_le`,
  `Real.not_isWellDistributedModOne_of_periodic_fract_of_one_le`.
-/

@[expose] public section

namespace Real

/-! ### Nearest-integer distance characterizations -/

/-- The distance $\|\theta\|$ to the nearest integer never exceeds $|\theta|$. -/
theorem distInt_le_abs (θ : ℝ) : distInt θ ≤ |θ| := by
  simpa only [Int.cast_zero, sub_zero] using distInt_le_abs_sub_int θ 0

/-- The distance to the nearest integer depends only on the fractional part $\{\theta\}$. -/
@[simp, grind =]
theorem distInt_fract (θ : ℝ) : distInt (Int.fract θ) = distInt θ := by
  rw [Int.fract, distInt_sub_intCast]

/-- The nearest-integer distance $\|\theta\|$ is the least element of
$\{|\theta - t| : t \in \mathbb{Z}\}$. -/
theorem isLeast_abs_sub_int_distInt (θ : ℝ) :
    IsLeast {y : ℝ | ∃ t : ℤ, y = |θ - t|} (distInt θ) :=
  ⟨exists_int_distInt_eq θ, by rintro _ ⟨t, rfl⟩; exact distInt_le_abs_sub_int θ t⟩

/-- The family of distances $|\theta - t|$ for $t \in \mathbb{Z}$ is bounded below in
$\mathbb{R}$. -/
theorem bddBelow_range_abs_sub_int (θ : ℝ) : BddBelow (Set.range fun t : ℤ ↦ |θ - t|) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩

/-- Infimum formula $\|\theta\| = \inf_{t \in \mathbb{Z}} |\theta - t|$ for the nearest-integer
distance. -/
theorem distInt_eq_ciInf (θ : ℝ) : distInt θ = ⨅ t : ℤ, |θ - t| := by
  refine le_antisymm (le_ciInf (distInt_le_abs_sub_int θ)) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq θ
  rw [hm]
  exact ciInf_le (bddBelow_range_abs_sub_int θ) m

end Real

namespace CircleMethod

/-! ### Fractional-part and nearest-integer bounds for `CircleMethod.stdExp` -/

/-- The additive character $e(x) = \exp(2\pi i x)$ depends only on the fractional part $\{x\}$. -/
@[simp, grind =]
theorem stdExp_fract (x : ℝ) : stdExp (Int.fract x) = stdExp x := by
  rw [Int.fract, stdExp_sub_intCast]

/-- Evaluation $e(1/2) = -1$ of the standard additive character at $1/2$. -/
theorem stdExp_half : stdExp (1 / 2 : ℝ) = -1 := by
  rw [stdExp_def,
    show (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Translation invariance $|e(\alpha) - e(\beta)| = |e(\alpha - \beta) - 1|$ of the chordal
distance on the unit circle. -/
theorem norm_stdExp_sub_stdExp_eq_norm_sub_one (α β : ℝ) :
    ‖stdExp α - stdExp β‖ = ‖stdExp (α - β) - 1‖ := by
  have hfac : stdExp α - stdExp β = stdExp β * (stdExp (α - β) - 1) := by
    rw [mul_sub, mul_one, ← stdExp_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_stdExp, one_mul]

/-- Linear upper bound $|e(x) - 1| \le 2\pi |x|$ for $x \in \mathbb{R}$. -/
theorem norm_stdExp_sub_one_le (x : ℝ) : ‖stdExp x - 1‖ ≤ 2 * Real.pi * |x| := by
  simpa only [stdExp_zero, sub_zero] using norm_stdExp_sub_stdExp_le x 0

/-- Nearest-integer upper bound $|e(\theta) - 1| \le 2\pi \|\theta\|$ for
$\theta \in \mathbb{R}$. -/
theorem norm_stdExp_sub_one_le_two_pi_mul_distInt (θ : ℝ) :
    ‖stdExp θ - 1‖ ≤ 2 * Real.pi * Real.distInt θ := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq θ
  rw [hm, ← stdExp_sub_intCast θ m]
  exact norm_stdExp_sub_one_le (θ - m)

/-- Nearest-integer Lipschitz bound $|e(\alpha) - e(\beta)| \le 2\pi \|\alpha - \beta\|$ for
$\alpha, \beta \in \mathbb{R}$. -/
theorem norm_stdExp_sub_stdExp_le_two_pi_mul_distInt (α β : ℝ) :
    ‖stdExp α - stdExp β‖ ≤ 2 * Real.pi * Real.distInt (α - β) := by
  rw [norm_stdExp_sub_stdExp_eq_norm_sub_one]
  exact norm_stdExp_sub_one_le_two_pi_mul_distInt (α - β)

end CircleMethod

namespace Real

/-! ### Equidistribution, well-distribution, and supremum guards -/

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ if for every pair
$a, b \in \mathbb{R}$ with $0 \le a < b \le 1$, the proportion of indices
$n \in \{1, \dots, N\}$ satisfying $a \le \{s_n\} \le b$ tends to $b - a$ as $N \to \infty$. -/
def IsEquidistributedModOne (s : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a))

/-- Definitional equality for `Real.IsEquidistributedModOne`. -/
theorem isEquidistributedModOne_def (s : ℕ → ℝ) :
    IsEquidistributedModOne s =
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a))) :=
  rfl

@[simp, grind =]
theorem isEquidistributedModOne_iff (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a)) :=
  Iff.rfl

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is well-distributed modulo $1$ if for every pair
$a, b \in \mathbb{R}$ with $0 \le a < b \le 1$, the supremum over shifts $m \in \mathbb{N}$ of
the discrepancy between $N^{-1}\, \#\{n \in \{1, \dots, N\} : a \le \{s_{n+m}\} \le b\}$ and
$b - a$ tends to $0$ as $N \to \infty$. -/
def IsWellDistributedModOne (s : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ ↦
        ⨆ m : ℕ,
          |(((Finset.Icc 1 N).filter fun n ↦
              a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
            (N : ℝ) - (b - a)|)
      Filter.atTop (nhds 0)

/-- Definitional equality for `Real.IsWellDistributedModOne`. -/
theorem isWellDistributedModOne_def (s : ℕ → ℝ) :
    IsWellDistributedModOne s =
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            ⨆ m : ℕ,
              |(((Finset.Icc 1 N).filter fun n ↦
                  a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
                (N : ℝ) - (b - a)|)
          Filter.atTop (nhds 0)) :=
  rfl

@[simp, grind =]
theorem isWellDistributedModOne_iff (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            ⨆ m : ℕ,
              |(((Finset.Icc 1 N).filter fun n ↦
                  a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
                (N : ℝ) - (b - a)|)
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The count of indices $n \in \{1, \dots, N\}$ with $a \le \{s_n\} \le b$ is at most $N$. -/
theorem card_filter_fract_Icc_le (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The empirical proportion of indices $n \in \{1, \dots, N\}$ with $a \le \{s_n\} \le b$ is
nonnegative. -/
theorem div_card_filter_fract_Icc_nonneg (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    0 ≤ (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The empirical proportion of indices $n \in \{1, \dots, N\}$ with $a \le \{s_n\} \le b$ never
exceeds $1$. -/
theorem div_card_filter_fract_Icc_le_one (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr (card_filter_fract_Icc_le s a b N)

/-- The discrepancy of the empirical frequency of $s$ on $\{1, \dots, N\}$ relative to $b - a$ is
at most $1 + |b - a|$. -/
theorem abs_div_card_filter_fract_Icc_sub_le (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) - (b - a)| ≤
      1 + |b - a| := by
  calc
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) - (b - a)|
      ≤ |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ)| + |b - a| :=
      abs_sub _ _
    _ = (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) + |b - a| := by
      rw [abs_of_nonneg (div_card_filter_fract_Icc_nonneg s a b N)]
    _ ≤ 1 + |b - a| := by gcongr; exact div_card_filter_fract_Icc_le_one s a b N

/-- For fixed $s$, $a$, $b$, and $N$, the family of shifted discrepancies indexed by
$m \in \mathbb{N}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_range_abs_div_card_filter_fract_sub (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
        (N : ℝ) - (b - a)|) :=
  ⟨1 + |b - a|, by
    rintro _ ⟨m, rfl⟩
    exact abs_div_card_filter_fract_Icc_sub_le (fun n ↦ s (n + m)) a b N⟩

/-- Every individual shifted discrepancy at shift $m \in \mathbb{N}$ is bounded by the supremum
over all shifts $k \in \mathbb{N}$. -/
theorem abs_div_card_filter_fract_sub_le_iSup (s : ℕ → ℝ) (a b : ℝ) (N m : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
      (N : ℝ) - (b - a)| ≤
      ⨆ k : ℕ,
        |(((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s (n + k)) ∧ Int.fract (s (n + k)) ≤ b).card : ℝ) /
          (N : ℝ) - (b - a)| :=
  le_ciSup (bddAbove_range_abs_div_card_filter_fract_sub s a b N) m

/-- The supremum of shifted discrepancies over $m \in \mathbb{N}$ is nonnegative. -/
theorem iSup_abs_div_card_filter_fract_sub_nonneg (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    0 ≤ ⨆ m : ℕ,
      |(((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
        (N : ℝ) - (b - a)| :=
  (abs_nonneg _).trans (abs_div_card_filter_fract_sub_le_iSup s a b N 0)

/-! ### Internal counting and limit helpers -/

private lemma card_filter_fract_Icc_eq_range_shift (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card =
      ((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s (n + 1)) ∧ Int.fract (s (n + 1)) ≤ b).card := by
  refine Finset.card_bij (fun n _ ↦ n - 1) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hn.1.1]
    exact hn.2
  · intro n₁ hn₁ n₂ hn₂ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hk.2⟩

private lemma abs_card_filter_fract_Icc_sub_range_le_one (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) -
      (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ)| ≤ 1 := by
  set c := ((Finset.range (N + 1)).filter fun n ↦
    a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card
  have hIcc_le : ((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card ≤ c := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hk.2⟩
  have hc_Icc : c ≤ ((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card + 1 := by
    refine (Finset.card_le_card
      (t := insert 0 ((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b)) fun k hk ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨by omega, by omega⟩, hk.2⟩
  have hRange_le : ((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card ≤ c := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have hc_Range : c ≤ ((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card + 1 := by
    refine (Finset.card_le_card
      (t := insert N ((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b)) fun k hk ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    rcases eq_or_ne k N with rfl | hkN
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, hk.2⟩
  have h1 : (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hIcc_le
  have h2 : (c : ℝ) ≤ (((Finset.Icc 1 N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) + 1 := by exact_mod_cast hc_Icc
  have h3 : (((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hRange_le
  have h4 : (c : ℝ) ≤ (((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) + 1 := by exact_mod_cast hc_Range
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_div_card_filter_fract_Icc_sub_range_le (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) -
      (((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ)| ≤
      1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [← sub_div, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right
      (abs_card_filter_fract_Icc_sub_range_le_one s a b N) hN_pos.le

private lemma abs_div_card_filter_fract_Icc_sub_shift_one_le (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + 1)) ∧ Int.fract (s (n + 1)) ≤ b).card : ℝ) / (N : ℝ)| ≤
      1 / (N : ℝ) := by
  rw [card_filter_fract_Icc_eq_range_shift s a b N, abs_sub_comm]
  exact abs_div_card_filter_fract_Icc_sub_range_le (fun n ↦ s (n + 1)) a b N

private lemma tendsto_of_abs_sub_le_inv_nat {f g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (hfg : ∀ N : ℕ, |f N - g N| ≤ 1 / (N : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  have hdiff : Filter.Tendsto (fun N : ℕ ↦ f N - g N) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simpa only [sub_zero, Real.norm_eq_abs] using hfg N
  simpa only [add_zero, add_sub_cancel] using hg.add hdiff

private lemma tendsto_zero_of_nonneg_of_le_add_inv_nat {f g : ℕ → ℝ}
    (hf0 : ∀ N : ℕ, 0 ≤ f N)
    (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hfg : ∀ N : ℕ, f N ≤ g N + 1 / (N : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hrhs : Filter.Tendsto (fun N : ℕ ↦ g N + 1 / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hg.add tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hf0 hfg

private lemma bddAbove_range_abs_div_card_filter_fract_range_sub (s : ℕ → ℝ) (a b : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      |(((Finset.range N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
        (N : ℝ) - (b - a)|) := by
  refine ⟨1 + |b - a|, ?_⟩
  rintro _ ⟨m, rfl⟩
  have h0 : 0 ≤ (((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : (((Finset.range N).filter fun n ↦
      a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
  calc
    |(((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ) - (b - a)|
      ≤ |(((Finset.range N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ)| +
        |b - a| := abs_sub _ _
    _ = (((Finset.range N).filter fun n ↦
          a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ) +
        |b - a| := by rw [abs_of_nonneg h0]
    _ ≤ 1 + |b - a| := by gcongr

/-! ### Shift invariance, indexing equivalences, and congruence properties -/

/-- Shifting a well-distributed sequence modulo $1$ by $k \in \mathbb{N}$ preserves
well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.shift {s : ℕ → ℝ} (hs : IsWellDistributedModOne s) (k : ℕ) :
    IsWellDistributedModOne (fun n ↦ s (n + k)) := by
  intro a b ha hab hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs a b ha hab hb)
    (fun N ↦ iSup_abs_div_card_filter_fract_sub_nonneg (fun n ↦ s (n + k)) a b N) fun N ↦ ?_
  refine ciSup_le fun m ↦ ?_
  simp_rw [show ∀ n : ℕ, n + m + k = n + (m + k) by omega]
  exact abs_div_card_filter_fract_sub_le_iSup s a b N (m + k)

/-- If a shifted sequence $n \mapsto s(n + k)$ is well-distributed modulo $1$, then $s$ itself is
well-distributed modulo $1$. -/
theorem IsWellDistributedModOne.of_shift {s : ℕ → ℝ} {k : ℕ}
    (hs : IsWellDistributedModOne (fun n ↦ s (n + k))) : IsWellDistributedModOne s := by
  induction k generalizing s with
  | zero => simpa only [Nat.add_zero] using hs
  | succ k ih =>
    have hstep : IsWellDistributedModOne (fun n ↦ s (n + 1)) :=
      ih (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hs)
    intro a b ha hab hb
    refine tendsto_zero_of_nonneg_of_le_add_inv_nat
      (fun N ↦ iSup_abs_div_card_filter_fract_sub_nonneg s a b N) (hstep a b ha hab hb)
      fun N ↦ ?_
    refine ciSup_le fun m ↦ ?_
    have hdiff := abs_div_card_filter_fract_Icc_sub_shift_one_le (fun n ↦ s (n + m)) a b N
    have hle := abs_div_card_filter_fract_sub_le_iSup (fun n ↦ s (n + 1)) a b N m
    simp_rw [show ∀ n : ℕ, n + 1 + m = n + m + 1 by omega] at hdiff
    linarith [abs_sub_le
      ((((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ))
      ((((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m + 1)) ∧ Int.fract (s (n + m + 1)) ≤ b).card : ℝ) / (N : ℝ))
      (b - a)]

/-- Well-distribution modulo $1$ is invariant under shifting indices by $k \in \mathbb{N}$. -/
theorem isWellDistributedModOne_shift_iff {s : ℕ → ℝ} (k : ℕ) :
    IsWellDistributedModOne (fun n ↦ s (n + k)) ↔ IsWellDistributedModOne s :=
  ⟨IsWellDistributedModOne.of_shift, fun hs ↦ hs.shift k⟩

/-- Shifting an equidistributed sequence modulo $1$ by $k \in \mathbb{N}$ preserves
equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.shift {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) (k : ℕ) :
    IsEquidistributedModOne (fun n ↦ s (n + k)) := by
  induction k with
  | zero => simpa only [Nat.add_zero] using hs
  | succ k ih =>
    intro a b ha hab hb
    refine tendsto_of_abs_sub_le_inv_nat (ih a b ha hab hb) fun N ↦ ?_
    rw [abs_sub_comm]
    simp_rw [show ∀ n : ℕ, n + (k + 1) = n + 1 + k by omega]
    exact abs_div_card_filter_fract_Icc_sub_shift_one_le (fun n ↦ s (n + k)) a b N

/-- If a shifted sequence $n \mapsto s(n + k)$ is equidistributed modulo $1$, then $s$ itself is
equidistributed modulo $1$. -/
theorem IsEquidistributedModOne.of_shift {s : ℕ → ℝ} {k : ℕ}
    (hs : IsEquidistributedModOne (fun n ↦ s (n + k))) : IsEquidistributedModOne s := by
  induction k generalizing s with
  | zero => simpa only [Nat.add_zero] using hs
  | succ k ih =>
    have hstep : IsEquidistributedModOne (fun n ↦ s (n + 1)) :=
      ih (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hs)
    intro a b ha hab hb
    exact tendsto_of_abs_sub_le_inv_nat (hstep a b ha hab hb)
      (abs_div_card_filter_fract_Icc_sub_shift_one_le s a b)

/-- Equidistribution modulo $1$ is invariant under shifting indices by $k \in \mathbb{N}$. -/
theorem isEquidistributedModOne_shift_iff {s : ℕ → ℝ} (k : ℕ) :
    IsEquidistributedModOne (fun n ↦ s (n + k)) ↔ IsEquidistributedModOne s :=
  ⟨IsEquidistributedModOne.of_shift, fun hs ↦ hs.shift k⟩

/-- Every sequence well-distributed modulo $1$ is equidistributed modulo $1$. -/
theorem IsWellDistributedModOne.isEquidistributedModOne {s : ℕ → ℝ}
    (hs : IsWellDistributedModOne s) : IsEquidistributedModOne s := by
  intro a b ha hab hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs a b ha hab hb)
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  simpa only [Real.norm_eq_abs, Nat.add_zero] using abs_div_card_filter_fract_sub_le_iSup s a b N 0

/-- Every shift $n \mapsto s(n + m)$ of a sequence well-distributed modulo $1$ is equidistributed
modulo $1$. -/
theorem IsWellDistributedModOne.isEquidistributedModOne_shift {s : ℕ → ℝ}
    (hs : IsWellDistributedModOne s) (m : ℕ) :
    IsEquidistributedModOne (fun n ↦ s (n + m)) :=
  (hs.shift m).isEquidistributedModOne

/-- Equivalence between `1`-indexed (`Finset.Icc 1 N`) and `0`-indexed (`Finset.range N`)
definitions of equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_range (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun n ↦
              a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a)) := by
  refine ⟨fun hs a b ha hab hb ↦ ?_, fun hr a b ha hab hb ↦ ?_⟩
  · refine tendsto_of_abs_sub_le_inv_nat (hs a b ha hab hb) fun N ↦ ?_
    rw [abs_sub_comm]
    exact abs_div_card_filter_fract_Icc_sub_range_le s a b N
  · exact tendsto_of_abs_sub_le_inv_nat (hr a b ha hab hb)
      (abs_div_card_filter_fract_Icc_sub_range_le s a b)

/-- Equivalence between `1`-indexed (`Finset.Icc 1 N`) and `0`-indexed (`Finset.range N`)
definitions of well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_range (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            ⨆ m : ℕ,
              |(((Finset.range N).filter fun n ↦
                  a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) /
                (N : ℝ) - (b - a)|)
          Filter.atTop (nhds 0) := by
  refine ⟨fun hs a b ha hab hb ↦ ?_, fun hr a b ha hab hb ↦ ?_⟩
  · refine tendsto_zero_of_nonneg_of_le_add_inv_nat
      (fun N ↦ (abs_nonneg _).trans
        (le_ciSup (bddAbove_range_abs_div_card_filter_fract_range_sub s a b N) 0))
      (hs a b ha hab hb) fun N ↦ ciSup_le fun m ↦ ?_
    have hdiff := abs_div_card_filter_fract_Icc_sub_range_le (fun n ↦ s (n + m)) a b N
    have hle := abs_div_card_filter_fract_sub_le_iSup s a b N m
    rw [abs_sub_comm] at hdiff
    linarith [abs_sub_le
      ((((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ))
      ((((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ))
      (b - a)]
  · refine tendsto_zero_of_nonneg_of_le_add_inv_nat
      (fun N ↦ iSup_abs_div_card_filter_fract_sub_nonneg s a b N)
      (hr a b ha hab hb) fun N ↦ ciSup_le fun m ↦ ?_
    have hdiff := abs_div_card_filter_fract_Icc_sub_range_le (fun n ↦ s (n + m)) a b N
    have hle := le_ciSup (bddAbove_range_abs_div_card_filter_fract_range_sub s a b N) m
    linarith [abs_sub_le
      ((((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ))
      ((((Finset.range N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ))
      (b - a)]

/-- Equivalence between taking the supremum over all shifts $m \in \mathbb{N}$ and over strictly
positive shifts $m \ge 1$ in `Real.IsWellDistributedModOne`. -/
theorem isWellDistributedModOne_iff_iSup_pos (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            ⨆ m : {m : ℕ // 1 ≤ m},
              |(((Finset.Icc 1 N).filter fun n ↦
                  a ≤ Int.fract (s (n + m.val)) ∧ Int.fract (s (n + m.val)) ≤ b).card : ℝ) /
                (N : ℝ) - (b - a)|)
          Filter.atTop (nhds 0) := by
  rw [← isWellDistributedModOne_shift_iff 1, isWellDistributedModOne_iff]
  let e : ℕ ≃ {m : ℕ // 1 ≤ m} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.le_add_left 1 k⟩
      invFun := fun m ↦ m.val - 1
      left_inv := fun k ↦ rfl
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (Nat.sub_add_cancel hm) }
  have heq : ∀ (a b : ℝ) (N : ℕ),
      (⨆ k : ℕ,
        |(((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s (n + k + 1)) ∧ Int.fract (s (n + k + 1)) ≤ b).card : ℝ) /
          (N : ℝ) - (b - a)|) =
      ⨆ m : {m : ℕ // 1 ≤ m},
        |(((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s (n + m.val)) ∧ Int.fract (s (n + m.val)) ≤ b).card : ℝ) /
          (N : ℝ) - (b - a)| := by
    intro a b N
    rw [← e.iSup_comp]
    refine iSup_congr fun k ↦ ?_
    have hk : ∀ n : ℕ, n + k + 1 = n + (e k).val := fun n ↦ Nat.add_assoc n k 1
    simp_rw [hk]
  simp_rw [heq]

/-- Pointwise agreement of fractional parts transfers equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.congr {s t : ℕ → ℝ} (hs : IsEquidistributedModOne s)
    (h : ∀ n, Int.fract (s n) = Int.fract (t n)) : IsEquidistributedModOne t := by
  intro a b ha hab hb
  simpa only [← h] using hs a b ha hab hb

/-- Equidistribution modulo $1$ depends only on the sequence of fractional parts. -/
theorem isEquidistributedModOne_congr {s t : ℕ → ℝ}
    (h : ∀ n, Int.fract (s n) = Int.fract (t n)) :
    IsEquidistributedModOne s ↔ IsEquidistributedModOne t :=
  ⟨fun hs ↦ hs.congr h, fun ht ↦ ht.congr fun n ↦ (h n).symm⟩

/-- Pointwise agreement of fractional parts transfers well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.congr {s t : ℕ → ℝ} (hs : IsWellDistributedModOne s)
    (h : ∀ n, Int.fract (s n) = Int.fract (t n)) : IsWellDistributedModOne t := by
  intro a b ha hab hb
  simpa only [← h] using hs a b ha hab hb

/-- Well-distribution modulo $1$ depends only on the sequence of fractional parts. -/
theorem isWellDistributedModOne_congr {s t : ℕ → ℝ}
    (h : ∀ n, Int.fract (s n) = Int.fract (t n)) :
    IsWellDistributedModOne s ↔ IsWellDistributedModOne t :=
  ⟨fun hs ↦ hs.congr h, fun ht ↦ ht.congr fun n ↦ (h n).symm⟩

/-- Replacing $s$ by its fractional-part sequence $n \mapsto \{s_n\}$ preserves equidistribution
modulo $1$. -/
theorem isEquidistributedModOne_fract_iff (s : ℕ → ℝ) :
    IsEquidistributedModOne (fun n ↦ Int.fract (s n)) ↔ IsEquidistributedModOne s :=
  isEquidistributedModOne_congr fun n ↦ Int.fract_fract (s n)

/-- Replacing $s$ by its fractional-part sequence $n \mapsto \{s_n\}$ preserves well-distribution
modulo $1$. -/
theorem isWellDistributedModOne_fract_iff (s : ℕ → ℝ) :
    IsWellDistributedModOne (fun n ↦ Int.fract (s n)) ↔ IsWellDistributedModOne s :=
  isWellDistributedModOne_congr fun n ↦ Int.fract_fract (s n)

/-- Perturbing a sequence by an integer sequence $z : \mathbb{N} \to \mathbb{Z}$ preserves
equidistribution modulo $1$. -/
theorem isEquidistributedModOne_add_int_iff (s : ℕ → ℝ) (z : ℕ → ℤ) :
    IsEquidistributedModOne (fun n ↦ s n + z n) ↔ IsEquidistributedModOne s :=
  isEquidistributedModOne_congr fun n ↦ Int.fract_add_intCast (s n) (z n)

/-- Perturbing a sequence by an integer sequence $z : \mathbb{N} \to \mathbb{Z}$ preserves
well-distribution modulo $1$. -/
theorem isWellDistributedModOne_add_int_iff (s : ℕ → ℝ) (z : ℕ → ℤ) :
    IsWellDistributedModOne (fun n ↦ s n + z n) ↔ IsWellDistributedModOne s :=
  isWellDistributedModOne_congr fun n ↦ Int.fract_add_intCast (s n) (z n)

/-- Modifying a sequence on a set of indices of natural density zero modulo $1$ preserves
equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.congr_zero_density {s t : ℕ → ℝ}
    (hs : IsEquidistributedModOne s)
    (hd : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          Int.fract (s n) ≠ Int.fract (t n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0)) :
    IsEquidistributedModOne t := by
  intro a b ha hab hb
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (t n) ∧ Int.fract (t n) ≤ b).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter fun n ↦
          a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    simp only [sub_zero, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hts : ((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (t n) ∧ Int.fract (t n) ≤ b).card ≤
          ((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card +
          ((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) ≠ Int.fract (t n)).card := by
        refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hst : Int.fract (s n) = Int.fract (t n)
        · exact Or.inl ⟨hn.1, hst ▸ hn.2⟩
        · exact Or.inr ⟨hn.1, hst⟩
      have hst : ((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card ≤
          ((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (t n) ∧ Int.fract (t n) ≤ b).card +
          ((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) ≠ Int.fract (t n)).card := by
        refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
        rw [Finset.mem_filter] at hn
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hst : Int.fract (s n) = Int.fract (t n)
        · exact Or.inl ⟨hn.1, hst.symm ▸ hn.2⟩
        · exact Or.inr ⟨hn.1, hst⟩
      have htsR : (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (t n) ∧ Int.fract (t n) ≤ b).card : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) ≠ Int.fract (t n)).card : ℝ) := by
        exact_mod_cast hts
      have hstR : (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b).card : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦
            a ≤ Int.fract (t n) ∧ Int.fract (t n) ≤ b).card : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) ≠ Int.fract (t n)).card : ℝ) := by
        exact_mod_cast hst
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  simpa only [add_zero, add_sub_cancel] using (hs a b ha hab hb).add hdiff

/-- Equidistribution modulo $1$ is invariant under modifying fractional parts on a set of indices
of natural density zero. -/
theorem isEquidistributedModOne_congr_zero_density {s t : ℕ → ℝ}
    (hd : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          Int.fract (s n) ≠ Int.fract (t n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0)) :
    IsEquidistributedModOne s ↔ IsEquidistributedModOne t := by
  refine ⟨fun hs ↦ hs.congr_zero_density hd, fun ht ↦ ht.congr_zero_density ?_⟩
  simp_rw [ne_comm (a := Int.fract (t _))]
  exact hd

/-! ### Negative witnesses and finite or periodic obstructions -/

/-- Any sequence whose fractional parts take only finitely many values is not equidistributed
modulo $1$. -/
theorem not_isEquidistributedModOne_of_finite_range_fract {s : ℕ → ℝ}
    (hf : (Set.range fun n ↦ Int.fract (s n)).Finite) :
    ¬ IsEquidistributedModOne s := by
  classical
  intro hs
  let F : Finset ℝ := hf.toFinset
  let k : ℕ := F.card
  let D : ℝ := 2 * (k : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  let a : Fin (k + 1) → ℝ := fun j ↦ 2 * (j.val : ℝ) / D
  let b : Fin (k + 1) → ℝ := fun j ↦ (2 * (j.val : ℝ) + 1) / D
  have hex : ∃ j : Fin (k + 1), ∀ x ∈ F, ¬ (a j ≤ x ∧ x ≤ b j) := by
    by_contra! hall
    choose g hg_mem hg_ab using hall
    let φ : Fin (k + 1) → F := fun j ↦ ⟨g j, hg_mem j⟩
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hφ
      have hgeq : g j₁ = g j₂ := congrArg Subtype.val hφ
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · have hj12 : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by
          exact_mod_cast Nat.add_one_le_iff.mpr hlt
        have hba : b j₁ < a j₂ := div_lt_div_of_pos_right (by linarith) hD_pos
        linarith [(hg_ab j₁).2, (hg_ab j₂).1]
      · exact Fin.ext heq
      · have hj21 : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by
          exact_mod_cast Nat.add_one_le_iff.mpr hgt
        have hba : b j₂ < a j₁ := div_lt_div_of_pos_right (by linarith) hD_pos
        linarith [(hg_ab j₂).2, (hg_ab j₁).1]
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨j, hj⟩ := hex
  have ha0 : 0 ≤ a j := div_nonneg (by positivity) hD_pos.le
  have hab : a j < b j := div_lt_div_of_pos_right (by linarith) hD_pos
  have hb1 : b j ≤ 1 := by
    rw [div_le_one hD_pos]
    have hjk : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    linarith
  have hlim := hs (a j) (b j) ha0 hab hb1
  have hempty : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n ↦ a j ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ b j) = ∅ := by
    intro N
    rw [Finset.filter_eq_empty_iff]
    intro n _
    exact hj (Int.fract (s n)) (hf.mem_toFinset.mpr ⟨n, rfl⟩)
  simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_div] at hlim
  have h0 : (0 : ℝ) = b j - a j := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- Any sequence whose fractional parts take only finitely many values is not well-distributed
modulo $1$. -/
theorem not_isWellDistributedModOne_of_finite_range_fract {s : ℕ → ℝ}
    (hf : (Set.range fun n ↦ Int.fract (s n)).Finite) :
    ¬ IsWellDistributedModOne s :=
  fun hs ↦ not_isEquidistributedModOne_of_finite_range_fract hf hs.isEquidistributedModOne

/-- No constant sequence $n \mapsto c$ is equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_const (c : ℝ) :
    ¬ IsEquidistributedModOne (fun _ ↦ c) :=
  not_isEquidistributedModOne_of_finite_range_fract (Set.finite_range_const)

/-- No constant sequence $n \mapsto c$ is well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_const (c : ℝ) :
    ¬ IsWellDistributedModOne (fun _ ↦ c) :=
  fun hc ↦ not_isEquidistributedModOne_const c hc.isEquidistributedModOne

/-- Non-tautology witness: there exists a sequence $\mathbb{N} \to \mathbb{R}$ that is not
equidistributed modulo $1$. -/
theorem exists_not_isEquidistributedModOne : ∃ s : ℕ → ℝ, ¬ IsEquidistributedModOne s :=
  ⟨fun _ ↦ 0, not_isEquidistributedModOne_const 0⟩

/-- Non-tautology witness: there exists a sequence $\mathbb{N} \to \mathbb{R}$ that is not
well-distributed modulo $1$. -/
theorem exists_not_isWellDistributedModOne : ∃ s : ℕ → ℝ, ¬ IsWellDistributedModOne s :=
  ⟨fun _ ↦ 0, not_isWellDistributedModOne_const 0⟩

/-- Any sequence whose fractional parts are periodic with period $M \ge 1$ is not equidistributed
modulo $1$. -/
theorem not_isEquidistributedModOne_of_periodic_fract {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hper : ∀ n, Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsEquidistributedModOne s := by
  have hmul : ∀ q r : ℕ, Int.fract (s (r + M * q)) = Int.fract (s r) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      rw [show r + M * (q + 1) = (r + M * q) + M by ring, hper, ih]
  refine not_isEquidistributedModOne_of_finite_range_fract ?_
  refine ((Finset.range M).image fun r ↦ Int.fract (s r)).finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨n % M, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt n hM
  · conv_rhs => rw [← Nat.mod_add_div n M]
    exact (hmul (n / M) (n % M)).symm

/-- Any sequence whose fractional parts are periodic with period $M \ge 1$ is not well-distributed
modulo $1$. -/
theorem not_isWellDistributedModOne_of_periodic_fract {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hper : ∀ n, Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsWellDistributedModOne s :=
  fun hs ↦ not_isEquidistributedModOne_of_periodic_fract hM hper hs.isEquidistributedModOne

/-- Any sequence whose fractional parts are eventually periodic with period $M \ge 1$ is not
equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_of_eventually_periodic_fract {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M)
    (hper : ∀ᶠ n : ℕ in Filter.atTop, Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsEquidistributedModOne s := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hper
  rw [← isEquidistributedModOne_shift_iff N₀]
  refine not_isEquidistributedModOne_of_periodic_fract hM fun n ↦ ?_
  rw [show n + M + N₀ = n + N₀ + M by omega]
  exact hN₀ (n + N₀) (Nat.le_add_left N₀ n)

/-- Any sequence whose fractional parts are eventually periodic with period $M \ge 1$ is not
well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_of_eventually_periodic_fract {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M)
    (hper : ∀ᶠ n : ℕ in Filter.atTop, Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsWellDistributedModOne s :=
  fun hs ↦ not_isEquidistributedModOne_of_eventually_periodic_fract hM hper
    hs.isEquidistributedModOne

/-- Any sequence whose fractional parts are periodic with period $M \ge 1$ for all $n \ge 1$ is not
equidistributed modulo $1$. -/
theorem not_isEquidistributedModOne_of_periodic_fract_of_one_le {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hper : ∀ n : ℕ, 1 ≤ n → Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsEquidistributedModOne s :=
  not_isEquidistributedModOne_of_eventually_periodic_fract hM
    ((Filter.eventually_ge_atTop 1).mono hper)

/-- Any sequence whose fractional parts are periodic with period $M \ge 1$ for all $n \ge 1$ is not
well-distributed modulo $1$. -/
theorem not_isWellDistributedModOne_of_periodic_fract_of_one_le {s : ℕ → ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hper : ∀ n : ℕ, 1 ≤ n → Int.fract (s (n + M)) = Int.fract (s n)) :
    ¬ IsWellDistributedModOne s :=
  fun hs ↦ not_isEquidistributedModOne_of_periodic_fract_of_one_le hM hper
    hs.isEquidistributedModOne

end Real
