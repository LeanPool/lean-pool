/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactCollectiveTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityReconstruction
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Theorem4

/-!
# Preservation of compact normality under selection

Compact Condition Two descends to every finite continuity quantization.
Conversely, under complete determinism and linear growth, finite-alphabet
preservation at every stage of a nested nontrivial quantization family
reconstructs compact normality. This is the compact-metric transfer of
Kamae (1973), Lemma 4.1, p. 141.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter Topology

/-- Compact Condition Two implies finite Condition Two for every
continuity quantization. Lift a finite-normal sequence to a compact-normal
sequence, apply compact preservation, and quantize the selected sequence.
Kamae (1973), Lemma 4.1, p. 141, compact-metric reduction. -/
theorem compactConditionTwo_implies_finiteConditionTwo
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) (τ : ℕ → ℕ)
    (htwo : ConditionTwoCompact P τ) :
    ConditionTwo (quantizationLetterLaw P q) τ := by
  intro y hy
  obtain ⟨ξ, hξnormal, hquantize⟩ :=
    exists_compactNormal_lift_of_quantization P q y hy
  have hselected : IsCompactNormal P (fun n => ξ (τ n)) :=
    htwo ξ hξnormal
  have hfinite :
      IsWeightedNormal (quantizationLetterLaw P q)
        (quantizeSequence q (fun n => ξ (τ n))) :=
    compactNormal_quantize P q (fun n => ξ (τ n)) hselected
  simpa only [quantizeSequence_selection, hquantize] using hfinite

/-- Complete determinism and linear growth imply compact Condition Two
for a non-Dirac compact Borel probability. Apply the finite preservation
theorem to every stage of a nested nontrivial continuity quantization
family, then reconstruct compact normality from all finite stages.
Kamae (1973), Lemma 4.1, p. 141, compact-metric reduction. -/
theorem compactConditionFour_implies_conditionTwo
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ)
    (hfour : ConditionFourCompact τ) :
    ConditionTwoCompact P τ := by
  obtain ⟨Q⟩ := exists_compactPartitionFamily P hP
  change ConditionFour τ at hfour
  intro ξ hξ
  have hξstages :=
    (compactNormal_iff_all_quantized P Q ξ).mp hξ
  apply (compactNormal_iff_all_quantized P Q (fun n => ξ (τ n))).2
  intro m
  have hfinitePreservation :
      ConditionTwo (quantizationLetterLaw P (Q.stage m)) τ :=
    (theorem4 (quantizationLetterLaw P (Q.stage m)) τ
      (quantizationLetterLaw_nonpoint P (Q.stage m) (Q.two_positive m))
      hτ hgrowth).2.1.2 hfour
  have hselected :=
    hfinitePreservation (quantizeSequence (Q.stage m) ξ) (hξstages m)
  simpa only [quantizeSequence_selection] using hselected

end Agafonov.Kamae1973
