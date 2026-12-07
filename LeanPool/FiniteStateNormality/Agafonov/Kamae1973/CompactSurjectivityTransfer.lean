/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRandomFillAssembly
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactPreservationTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRandomFillDefs

/-!
# Surjectivity of selection on compact-normal sequences

Under the compact condition (iv), selection maps compact-normal sequences
onto the compact-normal sequences. Normality is preserved by the
preservation transfer; conversely, a compact-normal target is the
selected subsequence of a compact-normal random fill, because the random
fill places the target exactly on the selected coordinates. This is the
implication (iv) ⇒ (iii) of Kamae (1973), Theorem 4, for a compact metric
alphabet, with the paper's random-filling argument (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory

/-- Under the compact condition (iv), the image of the compact-normal
sequences under selection is exactly the set of compact-normal sequences.
Kamae (1973), Theorem 4, implication (iv) ⇒ (iii), compact metric
alphabet. -/
theorem compactConditionFour_implies_conditionThree
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ)
    (hfour : ConditionFourCompact τ) :
    ConditionThreeCompact P τ := by
  ext η
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact compactConditionFour_implies_conditionTwo P hP τ hτ hgrowth hfour ξ hξ
  · intro hη
    obtain ⟨Q⟩ := exists_compactPartitionFamily P hP
    obtain ⟨z, hz⟩ :=
      exists_compactNormal_randomFill P Q τ hτ hgrowth hfour η hη
    exact ⟨compactRandomFill τ η z, hz, (compactRandomFill_selected τ hτ η z).symm⟩

end Agafonov.Kamae1973
