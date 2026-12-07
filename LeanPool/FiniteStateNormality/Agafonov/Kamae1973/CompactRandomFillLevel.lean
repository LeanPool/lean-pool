/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactQuantizationMeasure
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityDescends

/-!
# Almost-sure normality at one compact quantization level

For a fixed finite continuity quantization, the compact random fill becomes
the finite-alphabet random fill after quantization. The finite-alphabet
almost-sure theorem therefore transfers through the pushforward product
measure. This is the one-level step in Kamae (1973), statement (4.9),
pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter

/-- The finite-alphabet random fill is measurable as a function of its
independent noise sequence. This is the finite-coordinate measurability
used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem measurable_randomFill_sequence
    {b : ℕ} (τ : ℕ → ℕ) (y : ℕ → Fin b) :
    Measurable (fun z : ℕ → Fin b => randomFill τ y z) := by
  classical
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k ∈ Set.range τ
  · have heq :
        (fun z : ℕ → Fin b => randomFill τ y z k) =
          fun _ => y (Classical.choose hk) := by
      funext z
      simp only [randomFill, dite_eq_left hk]
    rw [heq]
    exact measurable_const
  · have heq :
        (fun z : ℕ → Fin b => randomFill τ y z k) =
          fun z => z k := by
      funext z
      simp only [randomFill, dite_eq_right hk]
    rw [heq]
    exact measurable_pi_apply k

/-- At each fixed continuity-quantization level, almost every compact
independent noise sequence gives a weighted-normal quantized random fill.
The proof transfers the finite-alphabet random-fill theorem through the
quantization map, as in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem compactRandomFill_quantized_ae_normal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (Q : CompactPartitionFamily X P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hfour : ConditionFourCompact τ)
    (η : ℕ → X) (hη : IsCompactNormal P η)
    (m : ℕ) :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => P)),
      IsWeightedNormal (quantizationLetterLaw P (Q.stage m))
        (quantizeSequence (Q.stage m) (compactRandomFill τ η z)) := by
  classical
  let q : CompactQuantization X P := Q.stage m
  let p : LetterDistribution q.size := quantizationLetterLaw P q
  let y : ℕ → Fin q.size := quantizeSequence q η
  change ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => P)),
    IsWeightedNormal p (quantizeSequence q (compactRandomFill τ η z))
  have hy : IsWeightedNormal p y := by
    simpa [p, y] using compactNormal_quantize P q η hη
  have hcd : ConditionFour τ := hfour
  have hfinite :
      ∀ᵐ z' ∂(randomFillMeasure p),
        IsWeightedNormal p (randomFill τ y z') := by
    exact randomFill_normal p τ hτ hgrowth hcd y hy
  have hnormalSet :
      MeasurableSet
        {z' : ℕ → Fin q.size |
          IsWeightedNormal p (randomFill τ y z')} := by
    exact (weightedNormal_event_measurable p).preimage
      (measurable_randomFill_sequence τ y)
  have hmap :
      Measure.map (quantizeSequence q)
        (Measure.infinitePi (fun _ : ℕ => P)) =
          randomFillMeasure p := by
    exact quantizedNoiseMeasure_eq_map P q
  have hfiniteMap :
      ∀ᵐ z' ∂Measure.map (quantizeSequence q)
          (Measure.infinitePi (fun _ : ℕ => P)),
        IsWeightedNormal p (randomFill τ y z') := by
    rw [hmap]
    exact hfinite
  have hquantizeMeasurable : Measurable (quantizeSequence q) :=
    quantizeSequence_measurable q
  have hnoise :
      ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => P)),
        IsWeightedNormal p (randomFill τ y (quantizeSequence q z)) := by
    exact
      (ae_map_iff hquantizeMeasurable.aemeasurable hnormalSet).mp hfiniteMap
  filter_upwards [hnoise] with z hz
  rw [compactRandomFill_quantize q τ η z]
  simpa [y] using hz

end Agafonov.Kamae1973
