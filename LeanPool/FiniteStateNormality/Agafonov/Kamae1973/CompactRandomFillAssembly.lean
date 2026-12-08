/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRandomFillLevel
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityReconstruction

/-!
# Almost-sure compact normality of the random fill

The formalization assembles almost-sure normality at all quantization levels
to obtain a compact-normal fill with the prescribed selected word.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter

/-- For almost every compact independent noise sequence, the compact random
fill along a selection satisfying the compact condition (iv) is compact
normal. -/
theorem compactRandomFill_ae_normal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : CompactPartitionFamily X P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hfour : ConditionFourCompact τ)
    (η : ℕ → X) (hη : IsCompactNormal P η) :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => P)),
      IsCompactNormal P (compactRandomFill τ η z) := by
  have hall :
      ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => P)),
        ∀ m : ℕ,
          IsWeightedNormal (quantizationLetterLaw P (Q.stage m))
            (quantizeSequence (Q.stage m) (compactRandomFill τ η z)) :=
    ae_all_iff.2 fun m =>
      compactRandomFill_quantized_ae_normal P Q τ hτ hgrowth hfour η hη m
  filter_upwards [hall] with z hz
  exact compactNormal_of_all_quantized P Q (compactRandomFill τ η z) hz

/-- Some compact random fill along a selection satisfying the compact
condition (iv) is compact normal. -/
theorem exists_compactNormal_randomFill
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : CompactPartitionFamily X P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hfour : ConditionFourCompact τ)
    (η : ℕ → X) (hη : IsCompactNormal P η) :
    ∃ z : ℕ → X,
      IsCompactNormal P (compactRandomFill τ η z) := by
  have : (ae (Measure.infinitePi (fun _ : ℕ => P))).NeBot :=
    ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  exact (compactRandomFill_ae_normal P Q τ hτ hgrowth hfour η hη).exists

end Agafonov.Kamae1973
