/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillAllTimes
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ExpectedFillFrequency

/-!
# One-word frequencies for the random fill

For a nonempty word, the empirical count is the sum of its centered random
fluctuation and its deterministic expected count. Their two limits give the
Bernoulli word mass. The empty word is counted at every start. This is the
one-word almost-sure convergence step in Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- The centered random average plus the expected word frequency is exactly
the empirical random-fill word frequency. This is the finite algebraic
splitting used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem centeredFillAverage_add_expectedWordFrequency
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y z : ℕ → Fin b)
    (N : ℕ) (w : Fin q → Fin b) :
    centeredFillSum P τ y N w z / (N : ℝ) +
        expectedWordCount P τ y N w / (N : ℝ) =
      (wordCount (randomFill τ y z) (List.ofFn w) N : ℝ) /
        (N : ℝ) := by
  rw [wordCount_randomFill_eq_sum_hit]
  unfold centeredFillSum centeredFillHit expectedWordCount
  rw [Finset.sum_sub_distrib, ← add_div, sub_add_cancel]

/-- The empty word has limiting frequency one for every stream. This is the
zero-length case of the word-frequency conclusion in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem wordCount_empty_frequency
    {C : Type*} [DecidableEq C] (x : ℕ → C) :
    Tendsto
      (fun N => (wordCount x [] N : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨1, fun N hN => ?_⟩
  have hNpos : 0 < N :=
    lt_of_lt_of_le Nat.zero_lt_one hN
  have hNne : (N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  simpa [wordCount, prefixList, hNne] using hε

/-- For each finite word, almost every independent fill has the prescribed
Bernoulli frequency. This combines deterministic expected-frequency
convergence with centered almost-sure convergence in Kamae (1973), statement
(4.9), pp. 142–147. -/
theorem ae_randomFill_wordFrequency
    {b : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (w : List (Fin b)) :
    ∀ᵐ z ∂(randomFillMeasure P),
      Filter.Tendsto
        (fun N => (wordCount (randomFill τ y z) w N : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 (P.wordMass w)) := by
  by_cases hw : w = []
  · subst w
    exact Filter.Eventually.of_forall fun z => by
      simpa using
        (wordCount_empty_frequency (randomFill τ y z))
  · have hq : 0 < w.length := List.length_pos_of_ne_nil hw
    refine
      (ae_centeredFillAverage_tendsto P τ y hq w.get).mono ?_
    intro z hcentered
    have hexpected :=
      expectedWordFrequency_tendsto
        P τ hτ hgrowth hcd y hy hq w.get
    have hsum :
        Tendsto
          (fun N =>
            centeredFillSum P τ y N w.get z / (N : ℝ) +
              expectedWordCount P τ y N w.get / (N : ℝ))
          atTop (𝓝 (P.wordMass w)) := by
      simpa [List.ofFn_get] using hcentered.add hexpected
    refine hsum.congr' ?_
    exact Filter.Eventually.of_forall fun N => by
      simpa [List.ofFn_get] using
        (centeredFillAverage_add_expectedWordFrequency
          P τ y z N w.get)

end

end Agafonov.Kamae1973
