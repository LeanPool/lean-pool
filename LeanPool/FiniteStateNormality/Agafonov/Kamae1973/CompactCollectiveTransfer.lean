/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeBernoulliLift
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityDescends
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CollectiveImpliesCD

/-!
# Transfer from compact collectivity to finite collectivity

Finite quantizations transfer the compact collectivity condition to finite
alphabets. The formal proof uses this transfer for complete determinism.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter Topology

/-- Compact Condition One implies finite Condition One for every
continuity quantization. The proof lifts a finite normal sequence to a
compact-normal sequence, applies compact collectivity, and descends the
selected frequencies through the quantization. -/
theorem compactConditionOne_implies_finiteConditionOne
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) (τ : ℕ → ℕ)
    (hone : ConditionOneCompact P τ) :
    ConditionOne (quantizationLetterLaw P q) τ := by
  intro y hy
  obtain ⟨ξ, hξnormal, hquantize⟩ :=
    exists_compactNormal_lift_of_quantization P q y hy
  have hξcollective : IsCompactCollective P ξ τ :=
    hone ξ hξnormal
  have hfiniteCollective :
      IsCollective (quantizationLetterLaw P q)
        (quantizeSequence q ξ) τ :=
    compactCollective_quantize P q ξ τ hξcollective
  simpa only [hquantize] using hfiniteCollective

/-- Compact Condition One implies complete determinism of the selector's
range indicator when the compact probability is non-Dirac. The proof
chooses a nontrivial finite continuity quantization and invokes Kamae's
finite-alphabet Condition One theorem. -/
theorem compactConditionOne_implies_conditionFour
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hone : ConditionOneCompact P τ) :
    ConditionFourCompact τ := by
  obtain ⟨q, _hmesh, hnontrivial⟩ :=
    exists_fine_continuity_quantization P hP (1 : ℝ) zero_lt_one
  have hfinite :
      ConditionOne (quantizationLetterLaw P q) τ :=
    compactConditionOne_implies_finiteConditionOne P q τ hone
  exact collectiveImpliesCD (quantizationLetterLaw P q) τ hτ
    (quantizationLetterLaw_nonpoint P q hnontrivial) hfinite


end Agafonov.Kamae1973
