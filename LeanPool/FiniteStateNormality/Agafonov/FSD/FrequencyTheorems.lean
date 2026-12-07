/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.FrequencyLower
public import LeanPool.FiniteStateNormality.Agafonov.FSD.FrequencyUpper
public import LeanPool.FiniteStateNormality.Agafonov.FSD.PeriodDimension

/-!
# Dimensions of binary frequency classes

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 5.5 and Corollary 5.6.
Bernoulli betting supplies the upper bounds. Eventually periodic streams
supply the matching lower bounds at rational frequencies.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology

private theorem relative_le_dim (X : Set Sequence) : rationalDimension X ≤ paperDim X :=
  (rationalDimensionLaws_holds.1 X).2.1

/-- At a rational frequency, both class dimensions equal its binary entropy (DLLM 5.5). -/
theorem rationalFrequencyDimension_holds : rationalFrequencyDimensionStatement := by
  intro a ha ha'
  have hu := rationalExactFrequency_dim_le a ha ha'
  have hl : binaryEntropy (a : ℝ) ≤ rationalDimension (ExactFrequency (a : ℝ)) := by
    rcases ha.eq_or_lt with rfl | ha0
    · simpa only [Rat.cast_zero, binaryEntropy_endpoints.1] using
        (rationalDimensionLaws_holds.1 (ExactFrequency (0 : ℝ))).1
    rcases ha'.eq_or_lt with rfl | ha1
    · simpa only [Rat.cast_one, binaryEntropy_endpoints.2] using
        (rationalDimensionLaws_holds.1 (ExactFrequency (1 : ℝ))).1
    exact rationalExactFrequency_dim_ge a (by exact_mod_cast ha0) (by exact_mod_cast ha1)
  have hm := relative_le_dim (ExactFrequency (a : ℝ))
  exact ⟨le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩

/-- At every real upper frequency bound through one half, both class dimensions
equal the entropy at that bound (DLLM 5.6). -/
theorem upperFrequencyDimension_holds : upperFrequencyDimensionStatement := by
  intro a ha hah
  have hu := upperFrequency_dim_le ha hah
  have hl : binaryEntropy a ≤ rationalDimension (UpperFrequency a) := by
    rcases ha.eq_or_lt with rfl | ha0
    · rw [binaryEntropy_endpoints.1]
      exact paperDim_nonneg _
    apply le_of_not_gt
    intro h
    have he : ∀ᶠ x in 𝓝 a, rationalDimension (UpperFrequency a) < binaryEntropy x :=
      binaryEntropy_continuous.continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he
    obtain ⟨p, hp, hpa⟩ := exists_rat_btwn (max_lt ha0 (sub_lt_self _ hδ))
    have hp0 : 0 < (p : ℝ) := (le_max_left _ _).trans_lt hp
    have hp1 : (p : ℝ) ≤ 1 := hpa.le.trans (hah.trans (by norm_num))
    have hdist : dist (p : ℝ) a < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hpa)]
      linarith [(le_max_right _ _).trans_lt hp]
    have hmono : rationalDimension (ExactFrequency (p : ℝ)) ≤
      rationalDimension (UpperFrequency a) := by
      apply rationalDimensionLaws_holds.2.1
      intro S hS
      have hf : Tendsto (oneFrequency S) atTop (𝓝 (p : ℝ)) := hS.1
      exact ⟨hf.limsup_eq.trans_le hpa.le, hS.2⟩
    have heq := (rationalFrequencyDimension_holds p (by exact_mod_cast hp0.le)
      (by exact_mod_cast hp1)).1
    exact (hnear hdist).not_ge (heq ▸ hmono)
  have hm := relative_le_dim (UpperFrequency a)
  exact ⟨le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩


end Agafonov.FSD
