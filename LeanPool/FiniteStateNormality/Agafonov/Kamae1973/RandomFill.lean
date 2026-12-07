/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillWord

/-!
# Almost-sure normality of the random fill

The one-word full-measure convergence events are intersected over the countable
set of finite words.  This proves the almost-sure random-fill statement and
then supplies one normal fill by nontriviality of the probability measure.
This is the final probabilistic assembly in Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open MeasureTheory

noncomputable section

/-- Almost every independent fill has all prescribed Bernoulli word
frequencies simultaneously.  This is the countable-intersection conclusion in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem randomFill_normal : RandomFillStatement := by
  unfold RandomFillStatement
  intro b P instP τ hτ hgrowth hcd y hy
  unfold IsWeightedNormal
  rw [MeasureTheory.ae_all_iff]
  intro w
  refine (ae_randomFill_wordFrequency P τ hτ hgrowth hcd y hy w).mono fun z hz => ?_
  simpa only [wordCount_fin_eq_blockCount] using hz

/-- A full-measure set of normal fills contains at least one fill.  This is the
existential random-fill conclusion used in Kamae (1973), statement (4.9),
pp. 142–147. -/
theorem exists_normal_randomFill
    {b : ℕ} (P : LetterDistribution b)
    [IsProbabilityMeasure (letterMeasure P)]
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y) :
    ∃ z : ℕ → Fin b, IsWeightedNormal P (randomFill τ y z) := by
  have hnormal :
      ∀ᵐ z ∂(randomFillMeasure P),
        IsWeightedNormal P (randomFill τ y z) := by
    exact randomFill_normal P τ hτ hgrowth hcd y hy
  exact hnormal.exists

end

end Agafonov.Kamae1973
