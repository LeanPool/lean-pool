/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryScheduleExists
public import LeanPool.FiniteStateNormality.Agafonov.ADSDCappedDimension
public import LeanPool.FiniteStateNormality.Agafonov.ADSDDiracDimension
public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedDimensionChain
public import LeanPool.FiniteStateNormality.Agafonov.ADSDExtendedDirac
public import LeanPool.FiniteStateNormality.Agafonov.ADSDPositiveGammaDimension
public import LeanPool.FiniteStateNormality.Agafonov.ADSDRelativeComparatorIff
public import LeanPool.FiniteStateNormality.Agafonov.ADSDSupportedDivergenceZero
public import LeanPool.FiniteStateNormality.Agafonov.AgafonovTheorem
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremTwoHolds
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3MixedCharacterization
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch42Proposition
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch43JoinWitness
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch5Theorems
public import LeanPool.FiniteStateNormality.Agafonov.BinomialTail
public import LeanPool.FiniteStateNormality.Agafonov.CountableStateSelection
public import LeanPool.FiniteStateNormality.Agafonov.FSD.AccountSeparation
public import LeanPool.FiniteStateNormality.Agafonov.FSD.CompressionCharacterization
public import LeanPool.FiniteStateNormality.Agafonov.FSD.FrequencyTheorems
public import LeanPool.FiniteStateNormality.Agafonov.FSD.NormalCapital
public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumTheorems
public import LeanPool.FiniteStateNormality.Agafonov.FullSupportCounterexamples
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactTheoremFour
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveComposition
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveNestedFloors
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveRestrictionCorollary
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveSelection
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveWriteAlongCorollary
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Theorem4
public import LeanPool.FiniteStateNormality.Agafonov.KamaeWeissTheorem
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import LeanPool.FiniteStateNormality.Agafonov.NormalityDimension
public import LeanPool.FiniteStateNormality.Agafonov.SupportBoundaryDivergence
public import LeanPool.FiniteStateNormality.Agafonov.WeightedAgafonov
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import LeanPool.FiniteStateNormality.Agafonov.WeightedOccupationAlmostSure
public import LeanPool.FiniteStateNormality.Agafonov.WeightedSchnorrStimm
public import LeanPool.FiniteStateNormality.DoobSelection.AgafonovTheorem
public import LeanPool.FiniteStateNormality.DoobSelection.Theorem

/-!
# Normal sequences and finite-state dimension

Source: url:https://github.com/xiangyazi24/finite-state-randomness-public/tree/261343916894472c7f0bc11d858feee875395471
Authors: Xiang Huang
Status: verified
Main declarations: `Agafonov.weighted_agafonov`, `Agafonov.kamae_weiss_uniform`,
  `Agafonov.Kamae1973.theorem4`, `Agafonov.Kamae1973.theorem4Compact`,
  `Agafonov.FSD.compressionCharacterization_holds`,
  `Agafonov.finiteStateDimension_eq_one_iff_normal`,
  `DoobSelection.measure_selectedPreimage_eq_of_ae_infinite`, `Agafonov.Becher.independentPairs`
Tags: normal numbers, finite-state dimension, selection rules, transducers, ergodic theory
MSC: 11K16, 37A25, 68Q45
-/
