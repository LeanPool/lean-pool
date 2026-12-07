/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactSurjectivityTransfer
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactCollectiveTransfer

/-!
# Kamae's Theorem 4 for a compact metric alphabet

For a Borel probability measure `P` on a compact metric space that is not
a point mass, and a strictly increasing selection `τ` of linear growth, the
four conditions of Kamae (1973), Theorem 4, are equivalent: every
compact-normal sequence is collective along `τ` (i), selection preserves
compact normality (ii), selection maps the compact-normal sequences onto
themselves (iii), and the selector is completely deterministic (iv).

The implications (i) ⇒ (iv), (iv) ⇒ (ii) and (iv) ⇒ (iii) are the
quantization transfers of the earlier modules; (iii) ⇒ (ii) is immediate
and (ii) ⇒ (i) tests compact normality on windows of length one.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped Topology

/-- If selection maps the compact-normal sequences onto themselves, it
preserves compact normality. Kamae (1973), Theorem 4, (iii) ⇒ (ii). -/
theorem compactConditionThree_implies_conditionTwo
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (τ : ℕ → ℕ)
    (hthree : ConditionThreeCompact P τ) :
    ConditionTwoCompact P τ := by
  intro ξ hξ
  have hmem : (fun n => ξ (τ n)) ∈
      {η : ℕ → X | ∃ ξ : ℕ → X,
        IsCompactNormal P ξ ∧ η = fun n => ξ (τ n)} := ⟨ξ, hξ, rfl⟩
  rw [hthree] at hmem
  exact hmem

/-- If selection preserves compact normality, every compact-normal
sequence is collective along the selection: a continuous letter test is a
continuous test on windows of length one. Kamae (1973), Theorem 4,
(ii) ⇒ (i). -/
theorem compactConditionTwo_implies_conditionOne
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (τ : ℕ → ℕ)
    (htwo : ConditionTwoCompact P τ) :
    ConditionOneCompact P τ := by
  intro ξ hξ F hF
  have hsel := htwo ξ hξ 1 (fun w : Fin 1 → X => F (w 0))
    (hF.comp (continuous_apply 0))
  have hint :
      ∫ w : Fin 1 → X, F (w 0) ∂(Measure.pi (fun _ : Fin 1 => P)) =
        ∫ x : X, F x ∂P :=
    (measurePreserving_funUnique P (Fin 1)).integral_comp' F
  rw [hint] at hsel
  simpa [compactWindow] using hsel

/-- Kamae (1973), Theorem 4, compact metric alphabet. -/
theorem theorem4Compact
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (τ : ℕ → ℕ)
    (hP : ¬ IsDiracMeasure P)
    (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) :
    (ConditionOneCompact P τ ↔ ConditionFourCompact τ) ∧
    (ConditionTwoCompact P τ ↔ ConditionFourCompact τ) ∧
    (ConditionThreeCompact P τ ↔ ConditionFourCompact τ) := by
  have h41 : ConditionOneCompact P τ → ConditionFourCompact τ :=
    compactConditionOne_implies_conditionFour P hP τ hτ
  have h42 : ConditionFourCompact τ → ConditionTwoCompact P τ :=
    compactConditionFour_implies_conditionTwo P hP τ hτ hgrowth
  have h43 : ConditionFourCompact τ → ConditionThreeCompact P τ :=
    compactConditionFour_implies_conditionThree P hP τ hτ hgrowth
  have h21 : ConditionTwoCompact P τ → ConditionOneCompact P τ :=
    compactConditionTwo_implies_conditionOne P τ
  have h32 : ConditionThreeCompact P τ → ConditionTwoCompact P τ :=
    compactConditionThree_implies_conditionTwo P τ
  exact ⟨⟨h41, fun h => h21 (h42 h)⟩,
    ⟨fun h => h41 (h21 h), h42⟩,
    ⟨fun h => h41 (h21 (h32 h)), h43⟩⟩

end Agafonov.Kamae1973
