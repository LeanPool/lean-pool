/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeBlockKL
public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativePinsker
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Relative divergence and weighted normality

Huang–Lutz–Mayordomo–Stull, Asymptotic Divergences and Strong Dichotomy,
Section II, condition (4): vanishing relative divergence from a weighted-normal
comparison sequence transfers normality. The result does not assume full support.
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Aligned blocking frequencies imply the corresponding empirical-law
coordinate limits, with the positive-block-count indexing of Section II. -/
private theorem ADSD_normalAt_of_blocking {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : IsWeightedBlockingNormal α S)
    (k : ℕ) (hk : 0 < k) : ADSDNormalAt α S k := by
  intro i
  have hword := hS (List.ofFn (blockWordEquiv b k i))
    (by simpa only [List.length_ofFn] using hk)
  have hshift : Tendsto
      (fun n : ℕ =>
        (stepBlockCount S (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℝ) /
          (n + 1))
      atTop (𝓝 (α.wordMass (List.ofFn (blockWordEquiv b k i)))) :=
    by
      have h := (Filter.tendsto_add_atTop_iff_nat
        (f := fun n : ℕ =>
          (stepBlockCount S (List.ofFn (blockWordEquiv b k i)) k 0 n : ℝ) / n)
        (l := 𝓝 (α.wordMass (List.ofFn (blockWordEquiv b k i)))) 1).2
        (by simpa only [List.length_ofFn] using hword)
      simpa only [Nat.cast_add, Nat.cast_one] using h
  change Tendsto
    (fun n : ℕ =>
      (stepBlockCount S (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℝ) /
        (n + 1))
    atTop (𝓝 (α.wordMass (List.ofFn (blockWordEquiv b k i))))
  exact hshift

/-- Empirical-law coordinate limits at every positive block length imply
aligned blocking normality; the list/function word enumeration is bijective. -/
private theorem ADSD_blocking_of_normalAt {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ∀ k : ℕ, 0 < k → ADSDNormalAt α S k) :
    IsWeightedBlockingNormal α S := by
  intro w hw
  let i : Fin (Fintype.card (Fin w.length → Fin b)) :=
    (blockWordEquiv b w.length).symm w.get
  have hcoord : Tendsto
      (fun n : ℕ =>
        (stepBlockCount S (List.ofFn (blockWordEquiv b w.length i))
          w.length 0 (n + 1) : ℝ) / (n + 1))
      atTop (𝓝 (α.wordMass (List.ofFn (blockWordEquiv b w.length i)))) :=
    hS w.length hw i
  have hword : List.ofFn (blockWordEquiv b w.length i) = w := by
    simp only [i, Equiv.apply_symm_apply, List.ofFn_get]
  rw [hword] at hcoord
  refine (Filter.tendsto_add_atTop_iff_nat
    (f := fun n : ℕ => (stepBlockCount S w w.length 0 n : ℝ) / n)
    (l := 𝓝 (α.wordMass w)) 1).1 ?_
  simpa only [Nat.cast_add, Nat.cast_one] using hcoord

/-- The aligned-coordinate criterion and weighted sliding normality agree,
using the weighted Niven equivalence and the n versus n+1 count convention. -/
theorem ADSD_isWeightedNormal_iff_normalAt {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b) :
    IsWeightedNormal α S ↔ ∀ k : ℕ, 0 < k → ADSDNormalAt α S k := by
  constructor
  · intro h k hk
    exact ADSD_normalAt_of_blocking α S
      ((isWeightedNormal_iff_blocking α S).mp h) k hk
  · intro h
    exact (isWeightedNormal_iff_blocking α S).mpr
      (ADSD_blocking_of_normalAt α S h)

/-- The nonnegative extended relative KL values converge to zero when their
limsup vanishes, including possible infinite values at early indices. -/
private theorem ADSD_relativeBlockKL_tendsto_zero {b : ℕ}
    (S T : ℕ → Fin b) (k : ℕ)
    (hrel : relativeUpperBlockDivergence S T k = 0) :
    Tendsto (relativeBlockKL S T k) atTop (𝓝 (0 : ℝ≥0∞)) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  change relativeUpperBlockDivergence S T k ≤ 0
  exact hrel.le

/-- The real L1 distance between two empirical laws at the same positive
block-count index. -/
private def ADSD_relativeBlockDistance {b : ℕ}
    (S T : ℕ → Fin b) (k n : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin k → Fin b)),
    |(empiricalBlockLaw S k n).prob i - (empiricalBlockLaw T k n).prob i|

private theorem ADSD_relativeBlockDistance_nonneg {b : ℕ}
    (S T : ℕ → Fin b) (k n : ℕ) :
    0 ≤ ADSD_relativeBlockDistance S T k n := by
  unfold ADSD_relativeBlockDistance
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

/-- The moving-denominator Pinsker inequality makes the empirical L1 distance
tend to zero when the relative upper block divergence vanishes. -/
private theorem ADSD_relativeBlockDistance_tendsto_zero {b : ℕ}
    (S T : ℕ → Fin b) (k : ℕ)
    (hrel : relativeUpperBlockDivergence S T k = 0) :
    Tendsto (fun n : ℕ => ADSD_relativeBlockDistance S T k n)
      atTop (𝓝 (0 : ℝ)) := by
  have hkl := ADSD_relativeBlockKL_tendsto_zero S T k hrel
  have hfinite :
      ENNReal.ofReal (2 * Real.log 2) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hproduct : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (2 * Real.log 2) * relativeBlockKL S T k n)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hmul := ENNReal.Tendsto.const_mul hkl (Or.inr hfinite)
    simpa only [mul_zero] using hmul
  have hsq : Tendsto
      (fun n : ℕ => ENNReal.ofReal ((ADSD_relativeBlockDistance S T k n) ^ 2))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hproduct
    · intro n
      exact bot_le
    · intro n
      exact ADSD_empiricalBlock_pinsker S T k n
  have hreal : Tendsto
      (fun n : ℕ =>
        (ENNReal.ofReal ((ADSD_relativeBlockDistance S T k n) ^ 2)).toReal)
      atTop (𝓝 (0 : ℝ)) :=
    (ENNReal.tendsto_toReal_zero_iff
      (f := fun n : ℕ =>
        ENNReal.ofReal ((ADSD_relativeBlockDistance S T k n) ^ 2))
      (hf := fun _ => ENNReal.ofReal_ne_top)).2 hsq
  have hsqReal : Tendsto
      (fun n : ℕ => (ADSD_relativeBlockDistance S T k n) ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hpoint (n : ℕ) :
        (ENNReal.ofReal ((ADSD_relativeBlockDistance S T k n) ^ 2)).toReal =
          (ADSD_relativeBlockDistance S T k n) ^ 2 :=
      ENNReal.toReal_ofReal (sq_nonneg _)
    simpa only [hpoint] using hreal
  have hsqrt : Tendsto
      (fun n : ℕ => Real.sqrt ((ADSD_relativeBlockDistance S T k n) ^ 2))
      atTop (𝓝 (Real.sqrt (0 : ℝ))) :=
    (Real.continuous_sqrt.tendsto 0).comp hsqReal
  have hpoint (n : ℕ) :
      Real.sqrt ((ADSD_relativeBlockDistance S T k n) ^ 2) =
        ADSD_relativeBlockDistance S T k n :=
    Real.sqrt_sq (ADSD_relativeBlockDistance_nonneg S T k n)
  simpa only [hpoint, Real.sqrt_zero] using hsqrt

/-- Vanishing L1 distance implies convergence of the difference in each
coordinate, without a positivity hypothesis on the comparison law. -/
private theorem ADSD_relativeBlock_coordinate_tendsto_zero {b : ℕ}
    (S T : ℕ → Fin b) (k : ℕ)
    (hrel : relativeUpperBlockDivergence S T k = 0)
    (i : Fin (Fintype.card (Fin k → Fin b))) :
    Tendsto
      (fun n : ℕ =>
        (empiricalBlockLaw S k n).prob i - (empiricalBlockLaw T k n).prob i)
      atTop (𝓝 (0 : ℝ)) := by
  have hdist := ADSD_relativeBlockDistance_tendsto_zero S T k hrel
  have habs : Tendsto
      (fun n : ℕ =>
        |(empiricalBlockLaw S k n).prob i - (empiricalBlockLaw T k n).prob i|)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hdist
    · intro n
      exact abs_nonneg _
    · intro n
      change |(empiricalBlockLaw S k n).prob i -
          (empiricalBlockLaw T k n).prob i| ≤
        ∑ j : Fin (Fintype.card (Fin k → Fin b)),
          |(empiricalBlockLaw S k n).prob j -
            (empiricalBlockLaw T k n).prob j|
      exact Finset.single_le_sum
        (f := fun j : Fin (Fintype.card (Fin k → Fin b)) =>
          |(empiricalBlockLaw S k n).prob j -
            (empiricalBlockLaw T k n).prob j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using habs)

/-- Section II, condition (4), at one positive block length: zero upper
relative divergence transfers empirical normality from T to S.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem II.1(4) (part). -/
theorem ADSD_relative_zero_normal_transfer_at {b : ℕ}
    (α : LetterDistribution b) (S T : ℕ → Fin b)
    (k : ℕ)
    (hT : ADSDNormalAt α T k)
    (hrel : relativeUpperBlockDivergence S T k = 0) :
    ADSDNormalAt α S k := by
  intro i
  have hdiff := ADSD_relativeBlock_coordinate_tendsto_zero S T k hrel i
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hT i)

/-- Section II, condition (4): a zero relative upper divergence from an
alpha-normal sequence forces alpha-normality, even at boundary distributions.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem II.2(4) (part). -/
theorem ADSD_relative_zero_normal_transfer {b : ℕ}
    (α : LetterDistribution b) (S T : ℕ → Fin b)
    (hT : IsWeightedNormal α T)
    (hrel : relativeUpperDivergence S T = 0) :
    IsWeightedNormal α S := by
  apply (ADSD_isWeightedNormal_iff_normalAt α S).2
  intro k hk
  exact ADSD_relative_zero_normal_transfer_at α S T k
    ((ADSD_isWeightedNormal_iff_normalAt α T).1 hT k hk)
    ((relativeUpperDivergence_eq_zero_iff S T).1 hrel k hk)

end
end Agafonov
