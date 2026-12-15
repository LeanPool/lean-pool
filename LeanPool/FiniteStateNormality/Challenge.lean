/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch5Theorems
public import LeanPool.FiniteStateNormality.Agafonov.FSD.CompressionCharacterization
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactTheoremFour
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Theorem4
public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissTheorem
public import LeanPool.FiniteStateNormality.Agafonov.NormalityDimension
public import LeanPool.FiniteStateNormality.Agafonov.WeightedAgafonov
public import LeanPool.FiniteStateNormality.DoobSelection.Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_weighted_agafonov.{u_1} :
    ∀ {b : ℕ} {Q : Type u_1} [Finite Q] (α : Agafonov.LetterDistribution b),
      α.FullSupport →
        ∀ (M : Agafonov.Selector (Fin b) Q) {x y : ℕ → Fin b},
          Agafonov.IsWeightedNormal α x →
            M.InfiniteOutput x → M.Produces x y → Agafonov.IsWeightedNormal α y :=
  sorry

public theorem problem_kamae_weiss_uniform :
    ∀ {b : ℕ},
      2 ≤ b →
        ∀ (S : List (Fin b) → Prop),
          Agafonov.FiniteSelectedResiduals S →
            ∀ {x y : ℕ → Fin b},
              Agafonov.IsNormal x →
                Agafonov.ProperOutput (Agafonov.languageSelector S) x →
                  (Agafonov.languageSelector S).Produces x y → Agafonov.IsNormal y :=
  sorry

public theorem problem_theorem4 :
    Agafonov.Kamae1973.Theorem4Statement :=
  sorry

public theorem problem_theorem4Compact.{u_1} :
    ∀ {X : Type u_1} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
      [BorelSpace X] (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
      (τ : ℕ → ℕ),
      ¬Agafonov.Kamae1973.IsDiracMeasure P →
        StrictMono τ →
          Agafonov.Kamae1973.HasLinearGrowth τ →
            (Agafonov.Kamae1973.ConditionOneCompact P τ ↔
                Agafonov.Kamae1973.ConditionFourCompact τ) ∧
              (Agafonov.Kamae1973.ConditionTwoCompact P τ ↔
                  Agafonov.Kamae1973.ConditionFourCompact τ) ∧
                (Agafonov.Kamae1973.ConditionThreeCompact P τ ↔
                  Agafonov.Kamae1973.ConditionFourCompact τ) :=
  sorry

public theorem problem_compressionCharacterization_holds :
    Agafonov.FSD.compressionCharacterizationStatement :=
  sorry

public theorem problem_finiteStateDimension_eq_one_iff_normal :
    ∀ {b : ℕ},
      2 ≤ b →
        ∀ (α : Agafonov.LetterDistribution b),
          α.FullSupport →
            ∀ (x : ℕ → Fin b),
              Agafonov.finiteStateDimension α x = 1 ↔ Agafonov.IsWeightedNormal α x :=
  sorry

public theorem problem_measure_selectedPreimage_eq_of_ae_infinite.{u_1, u_2} :
    ∀ {α : Type u_1} {Q : Type u_2} [Finite α] [MeasurableSpace α]
      [MeasurableSingletonClass α] (μ : MeasureTheory.Measure α)
      [MeasureTheory.IsProbabilityMeasure μ] (M : DoobSelection.Selector α Q),
      (∀ᵐ (x : ℕ → α) ∂DoobSelection.bernoulli μ, M.InfiniteOutput x) →
        ∀ {s : Set (ℕ → α)},
          MeasurableSet s →
            Eq (α := ENNReal)
              ((DoobSelection.bernoulli μ : Set (ℕ → α) → ENNReal)
                  (DoobSelection.selectedPreimage M s) :
                ENNReal)
              ((DoobSelection.bernoulli μ : Set (ℕ → α) → ENNReal) s : ENNReal) :=
  sorry

public theorem problem_independentPairs :
    Agafonov.Becher.independentPairsStatement :=
  sorry
