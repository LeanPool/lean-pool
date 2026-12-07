/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ZeroEntropyDisjoint
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompleteDeterminism

/-!
# Entropy-rate block ratios

The entropy rate of a stationary finite block family is the infimum of its
positive block-entropy ratios.  This file records the pointwise infimum bound
used in the entropy-transfer argument for Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

noncomputable section

/-- The entropy rate is below every positive block-entropy ratio.  This is the
pointwise infimum bound used in the entropy-transfer proof of Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem entropyRate_le_blockRatio {C : Type*} [Fintype C]
    (μ : BlockFamily C) {n : ℕ} (hn : 0 < n) :
    μ.entropyRate ≤ μ.blockEntropy n / (n : ℝ) := by
  let f : ℕ → ℝ := fun k =>
    μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k
    exact div_nonneg
      (finiteLawEntropy_nonneg
        (μ.law (k + 1)) (μ.nonneg (k + 1)) (μ.normalized (k + 1)))
      (Nat.cast_nonneg _)
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hf_nonneg k
  have hle := ciInf_le hf_bdd (n - 1)
  have hn_one : 1 ≤ n := hn
  have hn_cancel : n - 1 + 1 = n := Nat.sub_add_cancel hn_one
  simpa only [BlockFamily.entropyRate, f, hn_cancel] using hle

end

end Agafonov.Kamae1973
