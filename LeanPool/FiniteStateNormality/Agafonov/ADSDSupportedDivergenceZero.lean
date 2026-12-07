/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDSupportedComparator
public import LeanPool.FiniteStateNormality.Agafonov.DivergenceCharacterization
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Support-aware zero upper divergence characterization

For a stream whose symbols all have positive reference probability, weighted
normality is equivalent to vanishing global upper block divergence. The
forward implication uses continuity of KL on the fixed support face; the
reverse implication uses extended Pinsker. This is the support-aware form of
Huang, Lutz, Mayordomo, and Stull, *Asymptotic Divergences and Strong
Dichotomy* (2021), Lemma II.1(1)--(2) and Theorem II.2(1)--(2).
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- A supported stream cannot realize a block whose reference product
probability is zero. -/
private theorem ADSD_stepBlockCount_zero_of_supported {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b)
    (hx : ADSDSupported α x) (k : ℕ)
    (w : Fin k → Fin b) (hw : α.wordMass (List.ofFn w) = 0)
    (n : ℕ) :
    stepBlockCount x (List.ofFn w) k 0 n = 0 := by
  classical
  unfold stepBlockCount
  apply Finset.sum_eq_zero
  intro j _hj
  have hnot :
      prefixList (fun t => x (j * k + t)) k ≠ List.ofFn w := by
    intro hmatch
    have heq : (fun r : Fin k => x (j * k + r.val)) = w := by
      apply List.ofFn_injective
      simpa only [prefixList] using hmatch
    have hpositive : 0 < α.wordMass (List.ofFn w) := by
      rw [α.wordMass_ofFn]
      apply Finset.prod_pos
      intro r _hr
      rw [← congrFun heq r]
      exact hx (j * k + r.val)
    exact (ne_of_gt hpositive) hw
  simp [blockIndicator, hnot]

/-- The empirical block law of a supported stream is eventually (indeed,
at every index) confined to the support face of the reference block law. -/
private theorem ADSD_empirical_face_of_supported {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) (k : ℕ) :
    ∀ᶠ n in atTop,
      ∀ i : Fin (Fintype.card (Fin k → Fin b)),
        (α.blockLaw k).prob i = 0 →
          (empiricalBlockLaw S k n).prob i = 0 := by
  apply Filter.Eventually.of_forall
  intro n i hi
  have hword :
      α.wordMass (List.ofFn (blockWordEquiv b k i)) = 0 := hi
  have hcount := ADSD_stepBlockCount_zero_of_supported α S hS k
    (blockWordEquiv b k i) hword (n + 1)
  change
    (stepBlockCount S
      (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℝ) /
        (n + 1) = 0
  rw [hcount]
  simp

/-- The total variation distance between an empirical block law and its
reference block law. -/
private def ADSD_supported_empirical_distance {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k n : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin k → Fin b)),
    |(empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i|

private theorem ADSD_supported_empirical_distance_nonneg {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b) (k n : ℕ) :
    0 ≤ ADSD_supported_empirical_distance S α k n := by
  unfold ADSD_supported_empirical_distance
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

/-- Zero upper divergence forces the empirical block laws to converge in
total variation, without a full-support assumption on the reference law. -/
private theorem ADSD_supported_empirical_distance_tendsto_zero {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b)
    (hdiv : upperDivergence S α = 0)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ =>
      ADSD_supported_empirical_distance S α k n)
      atTop (𝓝 (0 : ℝ)) := by
  have hkl : Tendsto (blockKL S α k) atTop (𝓝 (0 : ℝ≥0∞)) :=
    blockKL_tendsto_zero_of_upperDivergence_eq_zero S α hdiv k hk
  have hfinite : ENNReal.ofReal (2 * Real.log 2) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hproduct : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (2 * Real.log 2) * blockKL S α k n)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have hmul := ENNReal.Tendsto.const_mul hkl (Or.inr hfinite)
    simpa only [mul_zero] using hmul
  have hsq : Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal
          ((ADSD_supported_empirical_distance S α k n) ^ 2))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hproduct
    · intro n
      exact bot_le
    · intro n
      change ENNReal.ofReal
          ((∑ i : Fin (Fintype.card (Fin k → Fin b)),
            |(empiricalBlockLaw S k n).prob i -
              (α.blockLaw k).prob i|) ^ 2) ≤
        ENNReal.ofReal (2 * Real.log 2) *
          (empiricalBlockLaw S k n).klBits (α.blockLaw k)
      exact ADSD_KL_pinsker_extended
        (empiricalBlockLaw S k n) (α.blockLaw k)
  have hreal : Tendsto
      (fun n : ℕ =>
        (ENNReal.ofReal
          ((ADSD_supported_empirical_distance S α k n) ^ 2)).toReal)
      atTop (𝓝 (0 : ℝ)) :=
    (ENNReal.tendsto_toReal_zero_iff
      (f := fun n : ℕ =>
        ENNReal.ofReal
          ((ADSD_supported_empirical_distance S α k n) ^ 2))
      (hf := fun _ => ENNReal.ofReal_ne_top)).2 hsq
  have hsqReal : Tendsto
      (fun n : ℕ =>
        (ADSD_supported_empirical_distance S α k n) ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hpoint (n : ℕ) :
        (ENNReal.ofReal
          ((ADSD_supported_empirical_distance S α k n) ^ 2)).toReal =
          (ADSD_supported_empirical_distance S α k n) ^ 2 :=
      ENNReal.toReal_ofReal (sq_nonneg _)
    simpa only [hpoint] using hreal
  have hsqrt : Tendsto
      (fun n : ℕ =>
        Real.sqrt ((ADSD_supported_empirical_distance S α k n) ^ 2))
      atTop (𝓝 (Real.sqrt (0 : ℝ))) :=
    (Real.continuous_sqrt.tendsto 0).comp hsqReal
  have hpoint (n : ℕ) :
      Real.sqrt ((ADSD_supported_empirical_distance S α k n) ^ 2) =
        ADSD_supported_empirical_distance S α k n :=
    Real.sqrt_sq (ADSD_supported_empirical_distance_nonneg S α k n)
  simpa only [hpoint, Real.sqrt_zero] using hsqrt

/-- Each empirical block coordinate converges to its reference coordinate
when the global upper divergence is zero. -/
private theorem ADSD_supported_empirical_coordinate_tendsto {b : ℕ}
    (S : ℕ → Fin b) (α : LetterDistribution b)
    (hdiv : upperDivergence S α = 0)
    (k : ℕ) (hk : 0 < k)
    (i : Fin (Fintype.card (Fin k → Fin b))) :
    Tendsto
      (fun n : ℕ =>
        (empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i)
      atTop (𝓝 (0 : ℝ)) := by
  have hdist :=
    ADSD_supported_empirical_distance_tendsto_zero S α hdiv k hk
  have habs : Tendsto
      (fun n : ℕ =>
        |(empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i|)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hdist
    · intro n
      exact abs_nonneg _
    · intro n
      change
        |(empiricalBlockLaw S k n).prob i - (α.blockLaw k).prob i| ≤
          ∑ j : Fin (Fintype.card (Fin k → Fin b)),
            |(empiricalBlockLaw S k n).prob j -
              (α.blockLaw k).prob j|
      exact Finset.single_le_sum
        (f := fun j : Fin (Fintype.card (Fin k → Fin b)) =>
          |(empiricalBlockLaw S k n).prob j - (α.blockLaw k).prob j|)
        (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using habs)

/-- Zero global upper divergence implies convergence of every positive
block-length empirical law to the corresponding reference block law. -/
private theorem ADSD_supported_normalAt_of_upperDivergence_zero {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hdiv : upperDivergence S α = 0)
    (k : ℕ) (hk : 0 < k) :
    ADSDNormalAt α S k := by
  intro i
  have hdiff :=
    ADSD_supported_empirical_coordinate_tendsto S α hdiv k hk i
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add_const ((α.blockLaw k).prob i)

/-- Supported normality makes every fixed-length upper block divergence
vanish by continuity of KL on the limiting support face. -/
private theorem ADSD_supported_upperBlockDivergence_zero {b : ℕ}
    (α : LetterDistribution b) (S : ℕ → Fin b)
    (hnormal : IsWeightedNormal α S)
    (hS : ADSDSupported α S)
    (k : ℕ) (hk : 0 < k) :
    upperBlockDivergence S α k = 0 := by
  have hnormalAt := (ADSD_isWeightedNormal_iff_normalAt α S).mp hnormal k hk
  have hface := ADSD_empirical_face_of_supported α S hS k
  have hkl := ADSD_KL_moving_tendsto_zero_of_face
    (α.blockLaw k)
    (fun n : ℕ => empiricalBlockLaw S k n)
    (fun _ : ℕ => α.blockLaw k)
    hnormalAt (fun _ => tendsto_const_nhds) hface
  change limsup
    (fun n : ℕ =>
      (empiricalBlockLaw S k n).klBits (α.blockLaw k))
    atTop = 0
  exact hkl.limsup_eq

/-- If a stream is supported by the reference distribution, its weighted
normality is equivalent to zero global upper divergence. This is the
support-aware form of Lemma II.1(1)--(2) and Theorem II.2(1)--(2) of
Huang, Lutz, Mayordomo, and Stull, *Asymptotic Divergences and Strong
Dichotomy* (2021). -/
theorem ADSD_isWeightedNormal_iff_upperDivergence_eq_zero_of_supported
    {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b)
    (hS : ADSDSupported α S) :
    IsWeightedNormal α S ↔ upperDivergence S α = 0 := by
  constructor
  · intro hnormal
    unfold upperDivergence
    rw [ENNReal.iSup_eq_zero]
    intro k
    rw [ADSD_supported_upperBlockDivergence_zero α S hnormal hS
      (k + 1) (Nat.succ_pos k)]
    exact ENNReal.zero_div
  · intro hdiv
    apply (ADSD_isWeightedNormal_iff_normalAt α S).2
    intro k hk
    exact ADSD_supported_normalAt_of_upperDivergence_zero α S hdiv k hk

end
end Agafonov
