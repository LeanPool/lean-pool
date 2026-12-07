/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapDecoderEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedStartEntropy

/-!
# Finite capped-gap entropy transfer

The decoder estimate for capped gaps and the first-bit entropy mixture at
selected starts combine before any limiting argument. This is the finite
entropy-transfer step in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- After subtracting the bad-span entropy allowance, the capped-gap block
entropy, weighted by the selected density, is bounded by the ordinary input
block entropy. This is the finite entropy-transfer inequality in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem finite_cappedGap_entropy_transfer
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L)
    {N m R : ℕ} (hN : 0 < N) (hR : 0 < R) :
    selectedDensity τ N *
        (finiteLawEntropy (empiricalLaw (cappedGap τ L) N m) -
          badSpanFraction τ N m R * Real.log ((L ^ m : ℕ) : ℝ)) ≤
      finiteLawEntropy (empiricalLaw (rangeIndicator τ) (τ N) R) := by
  have hdecoder :=
    cappedGap_entropy_le_selectedStart_add_bad
      τ hτ hL hN m R
  have hcorrected :
      finiteLawEntropy (empiricalLaw (cappedGap τ L) N m) -
          badSpanFraction τ N m R * Real.log ((L ^ m : ℕ) : ℝ) ≤
        finiteLawEntropy (selectedStartLaw τ N R) := by
    exact (sub_le_iff_le_add).2 hdecoder
  have hdensity : 0 ≤ selectedDensity τ N :=
    (selectedDensity_mem_Icc τ hτ hN).1
  calc
    selectedDensity τ N *
        (finiteLawEntropy (empiricalLaw (cappedGap τ L) N m) -
          badSpanFraction τ N m R * Real.log ((L ^ m : ℕ) : ℝ)) ≤
        selectedDensity τ N *
          finiteLawEntropy (selectedStartLaw τ N R) :=
      mul_le_mul_of_nonneg_left hcorrected hdensity
    _ ≤ finiteLawEntropy
          (empiricalLaw (rangeIndicator τ) (τ N) R) :=
      selectedStart_entropy_le_input τ hτ hN hR

end Agafonov.Kamae1973
