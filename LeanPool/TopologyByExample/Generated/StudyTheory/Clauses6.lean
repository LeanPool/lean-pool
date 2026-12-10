/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Slices.Sparse
import LeanPool.TopologyByExample.Axioms.TowerNumber
import LeanPool.TopologyByExample.Operators.ClosedExtension
import LeanPool.TopologyByExample.Operators.CountablePower
import LeanPool.TopologyByExample.Operators.OnePoint
import LeanPool.TopologyByExample.Operators.OpenExtension
import LeanPool.TopologyByExample.Operators.PointwiseFunctionSpace
import LeanPool.TopologyByExample.Operators.Product
import LeanPool.TopologyByExample.Operators.ProductTransfers
import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic
import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Rat
import LeanPool.TopologyByExample.Operators.Sum
import LeanPool.TopologyByExample.Spaces.CWCompactLandmarks
import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
import LeanPool.TopologyByExample.Spaces.CompactHausdorffBatch6ZfcEdF
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcExampleCoverage
import LeanPool.TopologyByExample.Theorems.ArcJoining
import LeanPool.TopologyByExample.Theorems.ArcObstructions
import LeanPool.TopologyByExample.Theorems.ArcScattered
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.AuxiliaryStudyTheorems
import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.BiconnectedSmallNormal
import LeanPool.TopologyByExample.Theorems.BiconnectedStrong
import LeanPool.TopologyByExample.Theorems.BiconnectedT0
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWCompact1D
import LeanPool.TopologyByExample.Theorems.CWCompactTheorems
import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
public import LeanPool.TopologyByExample.Theorems.CantorBendixsonRank
import LeanPool.TopologyByExample.Theorems.CardinalityBounds
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.CccSigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.ChainFullNormality
import LeanPool.TopologyByExample.Theorems.ChartCardinality
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteContinuum
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedAndIndiscreteTransfers
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.CompactHausdorffBatch4ZfcTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClassicalTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
import LeanPool.TopologyByExample.Theorems.CompactHausdorffDyadicTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffExistingHarvest
import LeanPool.TopologyByExample.Theorems.CompactHausdorffHereditarilyParacompactTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffParacompactOrderTheorems
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CompactHausdorffRadialCorsonTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffTransfers
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactScatteredAndT1Biconnected
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
import LeanPool.TopologyByExample.Theorems.CompletelyNormalConnectedScattered
import LeanPool.TopologyByExample.Theorems.ConnectedCardinality
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
import LeanPool.TopologyByExample.Theorems.CountableExtent
import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
import LeanPool.TopologyByExample.Theorems.CountablyCompactFullNormality
import LeanPool.TopologyByExample.Theorems.CountablyCompactRegular
import LeanPool.TopologyByExample.Theorems.DenseFilterExpansion
import LeanPool.TopologyByExample.Theorems.DiamondScatteredQuotient
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtension
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionTopology
import LeanPool.TopologyByExample.Theorems.DiscreteNaturalsPower
import LeanPool.TopologyByExample.Theorems.DispersionCriteria
import LeanPool.TopologyByExample.Theorems.DispersionLocallyConnectedObstructions
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
import LeanPool.TopologyByExample.Theorems.DispersionT0
import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
import LeanPool.TopologyByExample.Theorems.DomainTheoryFrontierTheorems
import LeanPool.TopologyByExample.Theorems.DomainTheoryLandmarks
import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
import LeanPool.TopologyByExample.Theorems.DoubleJones
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Ordinals
import LeanPool.TopologyByExample.Theorems.DowkerAlephTwo.Topology
import LeanPool.TopologyByExample.Theorems.EngelkingIntegration
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormalCountableParacompact
import LeanPool.TopologyByExample.Theorems.FullNormalSeparable
public import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HereditarilyConnectedDispersion
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphInvariance
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.HyperconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.KappaDowker.Basic
import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals
import LeanPool.TopologyByExample.Theorems.KappaDowker.Normal
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LocalArcBasics
import LeanPool.TopologyByExample.Theorems.LocalArcCardinality
import LeanPool.TopologyByExample.Theorems.LocallyConnectedZeroDimensional
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MetricSigmaBasis
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Basic
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Omega1Top
import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Setup
import LeanPool.TopologyByExample.Theorems.Morita.BingH
import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.BingSpace
import LeanPool.TopologyByExample.Theorems.Morita.MichaelType
import LeanPool.TopologyByExample.Theorems.NagataSmirnov
import LeanPool.TopologyByExample.Theorems.NormalArcObstruction
import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.NormalParacompactScattered
import LeanPool.TopologyByExample.Theorems.NotT1BiconnectedNoDispersion
import LeanPool.TopologyByExample.Theorems.OmegaBounded
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OpenProblemTheorems
import LeanPool.TopologyByExample.Theorems.OrderSeqCompact
import LeanPool.TopologyByExample.Theorems.OrderTopology
public import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.ParacompactScattered
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.PathDispersion
import LeanPool.TopologyByExample.Theorems.PathDispersionUltraconnected
import LeanPool.TopologyByExample.Theorems.PathToArc
import LeanPool.TopologyByExample.Theorems.PerfectlyNormalSigmaBasis
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
import LeanPool.TopologyByExample.Theorems.PolishSpacesDimDecomp
import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
import LeanPool.TopologyByExample.Theorems.PolishSpacesExclusionsV3
import LeanPool.TopologyByExample.Theorems.PolishSpacesGlue
import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
import LeanPool.TopologyByExample.Theorems.PolishSpacesSmallStrata
import LeanPool.TopologyByExample.Theorems.PolishSpacesZeroDimChar
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.PrueferPart01
import LeanPool.TopologyByExample.Theorems.PseudocompactCovers
import LeanPool.TopologyByExample.Theorems.RayExtensions
public import LeanPool.TopologyByExample.Theorems.Realcompact
import LeanPool.TopologyByExample.Theorems.RegularSigmaBasis
import LeanPool.TopologyByExample.Theorems.ScatteredMetricGDelta
import LeanPool.TopologyByExample.Theorems.ScatteredObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredStudyObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredZeroDimensional
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationQuotient
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
import LeanPool.TopologyByExample.Theorems.SigmaCompactMetacompact
import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional
import LeanPool.TopologyByExample.Theorems.SigmaDiscreteBase
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteNormal
import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris
import LeanPool.TopologyByExample.Theorems.SlitCompletion
public import LeanPool.TopologyByExample.Theorems.SmallClasses
import LeanPool.TopologyByExample.Theorems.SpaceProperties.NatProdOpcHomeo
import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
import LeanPool.TopologyByExample.Theorems.StationaryOrdinal
import LeanPool.TopologyByExample.Theorems.StoneCechConstruction
import LeanPool.TopologyByExample.Theorems.StoneCechZeroSetConstruction
import LeanPool.TopologyByExample.Theorems.StoneFiniteCode
public import LeanPool.TopologyByExample.Theorems.Submetrizable
import LeanPool.TopologyByExample.Theorems.SuslinCarrier
import LeanPool.TopologyByExample.Theorems.T0BiconnectedNoDispersionObstructions
import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch3Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch4Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch5Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch6Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch7Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch9Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedBiconnected
import LeanPool.TopologyByExample.Theorems.UltraconnectedDispersion
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.UniformCone
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Generated.StudyTheory.Definitions

/-! # Clauses of the topological implication table -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse

public section

namespace TopologyByExample.Generated.StudyTheory

universe u
open Set Filter Topology Cardinal

private theorem rule625 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [BaireSpace X]
    [TopologyByExample.CountableDenseHomogeneousSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.PolishSpaces.sigmaCompact_secondCountable_t2_baire_cdh_locallyCompact
private theorem clause625 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    ¬(SecondCountableTopology X) ∨ ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦
    Or.inr ((Classical.em (BaireSpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h4 ↦ Or.inr (@rule625 X
    ‹TopologicalSpace X› h0 h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies625 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause625 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule626 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [TopologyByExample.CountableDenseHomogeneousSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.OpenProblemTheorems.locallyCompactSpace_of_sigmaCompact_secondCountable_t2_cdh
private theorem clause626 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    ¬(SecondCountableTopology X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h3 ↦
    Or.inr (@rule626 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies626 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨33,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause626 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule627 (X : Type u) [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ¬(ContractibleSpace X) :=
    TopologyByExample.PolishSpaces.sigmaCompact_t2_baire_nowhereLocallyCompact_not_contractible
private theorem clause627 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    ¬(ContractibleSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr (@rule627 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies627 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause627 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule628 (X : Type u) [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ¬(TopologyByExample.FixedPointProperty X) :=
    PolishSpaces.sigmaCompact_t2_baire_nowhereLocallyCompact_not_fixedPointProperty
private theorem clause628 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    ¬(TopologyByExample.FixedPointProperty X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr (@rule628 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies628 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause628 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule629 (X : Type u) [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
    PolishSpaces.sigmaCompact_t2_baire_nowhereLocallyCompact_not_admitsTopologicalGroupStructure
private theorem clause629 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr (@rule629 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies629 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause629 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule630 (X : Type u) [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) :=
    PolishSpaces.sigmaCompact_t2_baire_nowhereLocallyCompact_not_hasDispersionPoint
private theorem clause630 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    ¬(TopologyByExample.HasDispersionPoint X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr (@rule630 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies630 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause630 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule631 (X : Type u) [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [SigmaCompactSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.sigmaCompact_t2_baire_nowhereLocallyCompact_subsingleton
private theorem clause631 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(BaireSpace X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨ (Subsingleton X)
    :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr (@rule631 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies631 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause631 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule632 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X] :
    TopologyByExample.MetacompactSpace X :=
    TopologyByExample.metacompactSpace_of_sigmaCompactSpace_of_t2Space
private theorem clause632 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨ ¬(T2Space
    X) ∨ (TopologyByExample.MetacompactSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun
    h1 ↦ Or.inr (@rule632 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies632 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause632 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule633 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X]
    [NormalSpace X] [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
    subsingleton_of_sigmaCompactSpace_of_t2Space_of_normalSpace_of_biconnectedSpace
private theorem clause633 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨ ¬(T2Space
    X) ∨ ¬(NormalSpace X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule633 X ‹TopologicalSpace X›
    h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies633 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause633 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule634 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] :
    SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X :=
    TopologyByExample.sigmaLocallyCompact_of_sigmaCompactSpace_of_weaklyLocallyCompactSpace
private theorem clause634 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (WeaklyLocallyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule634 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies634 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨118, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause634 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule635 (X : Type u) [TopologicalSpace X] (h1 : SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) :
    SigmaCompactSpace X :=
    TopologyByExample.sigmaCompactSpace_of_sigmaLocallyCompact h1
private theorem clause635 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) ∨ (SigmaCompactSpace X) :=
  (Classical.em (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X)).elim (fun h0 ↦ Or.inr
    (@rule635 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies635 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨118, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause635 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule636 (X : Type u) [TopologicalSpace X] (h1 : SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) :
    WeaklyLocallyCompactSpace X :=
    TopologyByExample.weaklyLocallyCompactSpace_of_sigmaLocallyCompact h1
private theorem clause636 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) ∨ (WeaklyLocallyCompactSpace X) :=
  (Classical.em (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X)).elim (fun h0 ↦ Or.inr
    (@rule636 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies636 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨118, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause636 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule637 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    FirstCountableTopology X :=
    inferInstance
private theorem clause637 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (FirstCountableTopology X) :=
  (Classical.em (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h0 ↦ Or.inr (@rule637 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies637 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨119, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause637 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule638 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.AbelianFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_abelianFundamentalGroup
private theorem clause638 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.AbelianFundamentalGroupSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule638 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies638 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨0, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause638 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule639 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    PreconnectedSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_connected
private theorem clause639 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (PreconnectedSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule639 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies639 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause639 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule640 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.FiniteFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_finiteFundamentalGroup
private theorem clause640 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.FiniteFundamentalGroupSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule640 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies640 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨54, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause640 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule641 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_finitelyGeneratedFundamentalGroup
private theorem clause641 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule641 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies641 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨57, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause641 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule642 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_pathPreconnected
private theorem clause642 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule642 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies642 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause642 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule643 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.TorsionFreeFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.simplyConnected_torsionFreeFundamentalGroup
private theorem clause643 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule643 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies643 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨131, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause643 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule644 (X : Type u) [TopologicalSpace X] [SimplyConnectedSpace X] :
    TopologyByExample.TrivialFirstHomologySpace X :=
    TopologyByExample.simplyConnected_trivialFirstHomology
private theorem clause644 (X : Type u) [TopologicalSpace X] : ¬(SimplyConnectedSpace X) ∨
    (TopologyByExample.TrivialFirstHomologySpace X) :=
  (Classical.em (SimplyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule644 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies644 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨120, of_decide_eq_true rfl⟩,
    false), (⟨137, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause644 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule645 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyLocallyHomogeneousSpace X]
    [TopologyByExample.AbelianHomeomorphismGroup X] [T0Space X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.slh_abelian_t0_discrete
private theorem clause645 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyLocallyHomogeneousSpace X) ∨
    ¬(TopologyByExample.AbelianHomeomorphismGroup X) ∨ ¬(T0Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.StronglyLocallyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.AbelianHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr
    ((Classical.em (T0Space X)).elim (fun h2 ↦ Or.inr (@rule645 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies645 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨124, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause645 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule646 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyLocallyHomogeneousSpace X] :
    TopologyByExample.OpenOrbitsSpace X :=
    TopologyByExample.HomeoGroups.slh_openOrbits
private theorem clause646 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyLocallyHomogeneousSpace X) ∨ (TopologyByExample.OpenOrbitsSpace X)
    :=
  (Classical.em (TopologyByExample.StronglyLocallyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    (@rule646 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies646 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨124, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause646 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule647 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyLocallyHomogeneousSpace X] [T1Space X] [PreconnectedSpace X] (h4 :
    ¬(TopologyByExample.TotallyPathDisconnectedSpace X)) :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.HomeoGroups.slh_t1_connected_not_totallyPathDisconnected_pathPreconnected h4
private theorem clause647 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyLocallyHomogeneousSpace X) ∨ ¬(T1Space X) ∨ ¬(PreconnectedSpace X)
    ∨ (TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (TopologyByExample.PathPreconnectedSpace
    X) :=
  (Classical.em (TopologyByExample.StronglyLocallyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h1 ↦ Or.inr ((Classical.em (PreconnectedSpace X)).elim
    (fun h2 ↦ Or.inr ((Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim Or.inl
    (fun h3 ↦ Or.inr (@rule647 X ‹TopologicalSpace X› h0 h1 h2 h3)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies647 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨124, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨135,
    of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause647 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule648 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyLocallyHomogeneousSpace X]
    [TopologyByExample.UniquelyHomogeneousSpace X] [T0Space X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.slh_uniquelyHomogeneous_t0_discrete
private theorem clause648 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyLocallyHomogeneousSpace X) ∨
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨ ¬(T0Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.StronglyLocallyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h1 ↦ Or.inr
    ((Classical.em (T0Space X)).elim (fun h2 ↦ Or.inr (@rule648 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies648 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨124, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause648 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule649 (X : Type u) [TopologicalSpace X] [TopologyByExample.SoberSpace X]
    [TopologyByExample.CoreCompactSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.locallyCompactSpace_of_sober_of_coreCompact
private theorem clause649 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.SoberSpace X) ∨
    ¬(TopologyByExample.CoreCompactSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.SoberSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CoreCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule649 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies649 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨121, of_decide_eq_true rfl⟩,
    false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause649 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule650 (X : Type u) [TopologicalSpace X] [TopologyByExample.SoberSpace X] :
    T0Space X :=
    inferInstance
private theorem clause650 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.SoberSpace X) ∨
    (T0Space X) :=
  (Classical.em (TopologyByExample.SoberSpace X)).elim (fun h0 ↦ Or.inr (@rule650 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies650 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨121, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause650 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule651 (X : Type u) [TopologicalSpace X] [TopologyByExample.SoberSpace X] :
    TopologyByExample.WellFilteredSpace X :=
    TopologyByExample.wellFilteredSpace_of_soberSpace
private theorem clause651 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.SoberSpace X) ∨
    (TopologyByExample.WellFilteredSpace X) :=
  (Classical.em (TopologyByExample.SoberSpace X)).elim (fun h0 ↦ Or.inr (@rule651 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies651 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨121, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause651 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule652 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyTwoHomogeneousSpace X] [TopologyByExample.AbelianHomeomorphismGroup
    X] [T0Space X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.stronglyTwoHomogeneous_abelian_t0_discrete
private theorem clause652 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyTwoHomogeneousSpace X) ∨
    ¬(TopologyByExample.AbelianHomeomorphismGroup X) ∨ ¬(T0Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.StronglyTwoHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.AbelianHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr
    ((Classical.em (T0Space X)).elim (fun h2 ↦ Or.inr (@rule652 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies652 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause652 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule653 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyTwoHomogeneousSpace X] :
    TopologyByExample.BihomogeneousSpace X :=
    TopologyByExample.HomeoGroups.stronglyTwoHomogeneous_bihomogeneous
private theorem clause653 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyTwoHomogeneousSpace X) ∨ (TopologyByExample.BihomogeneousSpace X)
    :=
  (Classical.em (TopologyByExample.StronglyTwoHomogeneousSpace X)).elim (fun h0 ↦ Or.inr (@rule653
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies653 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨12, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause653 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule654 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyTwoHomogeneousSpace X] (h2 : ¬(PreconnectedSpace X)) :
    TotallySeparatedSpace X :=
    TopologyByExample.HomeoGroups.stronglyTwoHomogeneous_not_connected_totallySeparated h2
private theorem clause654 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyTwoHomogeneousSpace X) ∨ (PreconnectedSpace X) ∨
    (TotallySeparatedSpace X) :=
  (Classical.em (TopologyByExample.StronglyTwoHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (PreconnectedSpace X)).elim Or.inl (fun h1 ↦ Or.inr (@rule654 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies654 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true), (⟨136, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause654 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule655 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyTwoHomogeneousSpace X] (h2 :
    ¬(TopologyByExample.PathPreconnectedSpace X)) :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    HomeoGroups.stronglyTwoHomogeneous_not_pathPreconnected_totallyPathDisconnected
      h2
private theorem clause655 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyTwoHomogeneousSpace X) ∨ (TopologyByExample.PathPreconnectedSpace
    X) ∨ (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.StronglyTwoHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim Or.inl (fun h1 ↦ Or.inr
    (@rule655 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies655 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true), (⟨135, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause655 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule656 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyTwoHomogeneousSpace X] [TopologyByExample.UniquelyHomogeneousSpace
    X] [T0Space X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.stronglyTwoHomogeneous_uniquelyHomogeneous_t0_discrete
private theorem clause656 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyTwoHomogeneousSpace X) ∨
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨ ¬(T0Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.StronglyTwoHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h1 ↦ Or.inr
    ((Classical.em (T0Space X)).elim (fun h2 ↦ Or.inr (@rule656 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies656 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause656 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule657 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] [CompletelyRegularSpace X] :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_stronglyConnectedSpace_of_completelyRegularSpace
private theorem clause657 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ ¬(CompletelyRegularSpace X) ∨
    (IndiscreteTopology X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyRegularSpace X)).elim (fun h1 ↦ Or.inr (@rule657 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies657 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause657 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule658 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] [TopologyByExample.FunctionallyHausdorffSpace X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace
private theorem clause658 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ ¬(TopologyByExample.FunctionallyHausdorffSpace
    X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FunctionallyHausdorffSpace X)).elim (fun h1 ↦ Or.inr (@rule658 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies658 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause658 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule659 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] :
    PreconnectedSpace X :=
    inferInstance
private theorem clause659 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule659 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies659 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause659 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule660 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.FSpace X :=
    TopologyByExample.stronglyConnected_fSpace
private theorem clause660 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ (TopologyByExample.FSpace X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule660 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies660 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    false), (⟨51, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause660 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule661 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.PseudocompactSpace X :=
    inferInstance
private theorem clause661 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ (TopologyByExample.PseudocompactSpace X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule661 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies661 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause661 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule662 (X : Type u) [TopologicalSpace X] [TopologyByExample.SubmetrizableSpace X]
    [CompletelyRegularSpace X] (h3 : Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :
    TopologyByExample.RealcompactSpace X :=
    realcompactSpace_of_submetrizableSpace_of_completelyRegularSpace_of_mk_le_two_pow_continuum
      h3
private theorem clause662 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SubmetrizableSpace X) ∨ ¬(CompletelyRegularSpace X) ∨ ¬(Cardinal.mk X ≤ 2 ^
    Cardinal.continuum) ∨ (TopologyByExample.RealcompactSpace X) :=
  (Classical.em (TopologyByExample.SubmetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyRegularSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (Cardinal.mk X ≤ 2 ^
    Cardinal.continuum)).elim (fun h2 ↦ Or.inr (@rule662 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies662 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨125, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, false), (⟨105,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause662 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule663 (X : Type u) [TopologicalSpace X] [TopologyByExample.SubmetrizableSpace X]
    [CountablyCompactSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.metrizableSpace_of_submetrizableSpace_of_countablyCompactSpace
private theorem clause663 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SubmetrizableSpace X) ∨ ¬(CountablyCompactSpace X) ∨
    (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.SubmetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CountablyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule663 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies663 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨125, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause663 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule664 (X : Type u) [TopologicalSpace X] [TopologyByExample.SubmetrizableSpace X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
    TopologyByExample.SubmetrizableSpace.functionallyHausdorffSpace
private theorem clause664 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SubmetrizableSpace X) ∨ (TopologyByExample.FunctionallyHausdorffSpace X) :=
  (Classical.em (TopologyByExample.SubmetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule664 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies664 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨125, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause664 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule665 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.AcyclicSpace X] :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.subsingleton_acyclic_contractible
private theorem clause665 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.AcyclicSpace X) ∨ (ContractibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AcyclicSpace X)).elim (fun h1 ↦ Or.inr (@rule665 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies665 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨2, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause665 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule666 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    TopologyByExample.HomeomorphismFixedPointProperty X :=
    TopologyByExample.HomeoGroups.subsingleton_admitsGroup_hfpp
private theorem clause666 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨
    (TopologyByExample.HomeomorphismFixedPointProperty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h1 ↦ Or.inr (@rule666 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies666 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause666 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule667 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.AdmitsHSpaceStructure X] :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.subsingleton_admitsHSpaceStructure_contractible
private theorem clause667 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.AdmitsHSpaceStructure X) ∨ (ContractibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsHSpaceStructure X)).elim (fun h1 ↦ Or.inr (@rule667 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies667 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨66, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause667 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule668 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.HomeomorphismFixedPointProperty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.HomeoGroups.subsingleton_hfpp_admitsGroup
private theorem clause668 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomeomorphismFixedPointProperty X)).elim (fun h1 ↦ Or.inr (@rule668 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies668 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause668 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule669 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.HomeomorphismFixedPointProperty X] :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.subsingleton_hfpp_contractible
private theorem clause669 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X) ∨ (ContractibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomeomorphismFixedPointProperty X)).elim (fun h1 ↦ Or.inr (@rule669 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies669 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause669 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule670 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AbelianFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.subsingleton_abelianFundamentalGroup
private theorem clause670 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AbelianFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule670 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies670 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨0, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause670 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule671 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AbelianHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.subsingleton_abelianHomeomorphismGroup
private theorem clause671 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AbelianHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule671 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies671 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause671 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule672 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.ArcConnectedSpace X :=
    inferInstance
private theorem clause672 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule672 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies672 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause672 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule673 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AsphericalSpace X :=
    TopologyByExample.CWComplexes.subsingleton_aspherical
private theorem clause673 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AsphericalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule673 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies673 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨8, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause673 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule674 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.BiconnectedSpace X :=
    inferInstance
private theorem clause674 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.BiconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule674 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies674 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause674 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule675 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.HomeoGroups.subsingleton_compactOpenHomeoGroup
private theorem clause675 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule675 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies675 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause675 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule676 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountableHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.subsingleton_countableHomeomorphismGroup
private theorem clause676 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountableHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule676 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies676 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨36, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause676 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule677 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    DiscreteTopology X :=
    inferInstance
private theorem clause677 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (DiscreteTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule677 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies677 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause677 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule678 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.subsingleton_finiteFundamentalGroup
private theorem clause678 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule678 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies678 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨54, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause678 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule679 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.subsingleton_finiteHomeomorphismGroup
private theorem clause679 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule679 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies679 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨55, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause679 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule680 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Finite X :=
    inferInstance
private theorem clause680 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Finite X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule680 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies680 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause680 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule681 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyGeneratedHomologySpace X :=
    TopologyByExample.CWComplexes.subsingleton_finitelyGeneratedHomology
private theorem clause681 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FinitelyGeneratedHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule681 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies681 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨58, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause681 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule682 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
    TopologyByExample.HomeoGroups.subsingleton_finitelyManyOrbitsSpace
private theorem clause682 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule682 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies682 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨59, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause682 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule683 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    IndiscreteTopology X :=
    inferInstance
private theorem clause683 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (IndiscreteTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule683 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies683 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨79, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause683 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule684 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.OpenOrbitsSpace X :=
    TopologyByExample.HomeoGroups.subsingleton_openOrbitsSpace
private theorem clause684 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.OpenOrbitsSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule684 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies684 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause684 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule685 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.StronglyTwoHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.subsingleton_stronglyTwoHomogeneousSpace
private theorem clause685 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.StronglyTwoHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule685 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies685 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨122, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause685 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule686 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.StronglyLocallyHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.subsingleton_stronglyLocallyHomogeneousSpace
private theorem clause686 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.StronglyLocallyHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule686 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies686 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨124, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause686 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule687 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionFreeFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.subsingleton_torsionFreeFundamentalGroup
private theorem clause687 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule687 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies687 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨131, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause687 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule688 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionFreeHomologySpace X :=
    TopologyByExample.CWComplexes.subsingleton_torsionFreeHomology
private theorem clause688 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionFreeHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule688 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies688 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨132, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause688 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule689 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.subsingleton_torsionHomeomorphismGroup
private theorem clause689 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule689 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies689 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨133, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause689 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule690 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TrivialFirstHomologySpace X :=
    TopologyByExample.CWComplexes.subsingleton_trivialFirstHomology
private theorem clause690 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TrivialFirstHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule690 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies690 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨137, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause690 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule691 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.UniquelyHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.subsingleton_uniquelyHomogeneousSpace
private theorem clause691 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.UniquelyHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule691 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies691 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause691 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule692 (X : Type u) [TopologicalSpace X] [Subsingleton X] (h2 :
    ¬(ContractibleSpace X)) :
    TopologyByExample.EulerCharacteristicZeroSpace X :=
    TopologyByExample.CWComplexes.subsingleton_not_contractible_eulerCharacteristicZero h2
private theorem clause692 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (ContractibleSpace X) ∨ (TopologyByExample.EulerCharacteristicZeroSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em (ContractibleSpace X)).elim
    Or.inl (fun h1 ↦ Or.inr (@rule692 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies692 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause692 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule693 (X : Type u) [TopologicalSpace X] [Subsingleton X]
    [TopologyByExample.RationallyAcyclicSpace X] :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.subsingleton_rationallyAcyclic_contractible
private theorem clause693 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.RationallyAcyclicSpace X) ∨ (ContractibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.RationallyAcyclicSpace X)).elim (fun h1 ↦ Or.inr (@rule693 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies693 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨104, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause693 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule694 (X : Type u) [TopologicalSpace X] [Subsingleton X] [SimplyConnectedSpace
    X] :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.subsingleton_simplyConnected_contractible
private theorem clause694 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(SimplyConnectedSpace X) ∨ (ContractibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em (SimplyConnectedSpace
    X)).elim (fun h1 ↦ Or.inr (@rule694 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies694 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨120, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause694 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule695 (X : Type u) [TopologicalSpace X] [TopologyByExample.TDSpace X]
    [TopologyByExample.CSpace X] :
    AlexandrovDiscrete X :=
    TopologyByExample.alexandrovDiscrete_of_tdSpace_of_cSpace
private theorem clause695 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.TDSpace X) ∨
    ¬(TopologyByExample.CSpace X) ∨ (AlexandrovDiscrete X) :=
  (Classical.em (TopologyByExample.TDSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CSpace X)).elim (fun h1 ↦ Or.inr (@rule695 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies695 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨127, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause695 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule696 (X : Type u) [TopologicalSpace X] [TopologyByExample.TDSpace X] :
    T0Space X :=
    TopologyByExample.t0Space_of_tdSpace
private theorem clause696 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.TDSpace X) ∨
    (T0Space X) :=
  (Classical.em (TopologyByExample.TDSpace X)).elim (fun h0 ↦ Or.inr (@rule696 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies696 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨127, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause696 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule697 (X : Type u) [TopologicalSpace X] [TopologyByExample.TDSpace X]
    [TopologyByExample.ScottTopologySpace X] :
    AlexandrovDiscrete X :=
    TopologyByExample.alexandrovDiscrete_of_tdSpace_of_scott
private theorem clause697 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.TDSpace X) ∨
    ¬(TopologyByExample.ScottTopologySpace X) ∨ (AlexandrovDiscrete X) :=
  (Classical.em (TopologyByExample.TDSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScottTopologySpace X)).elim (fun h1 ↦ Or.inr (@rule697 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies697 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨127, of_decide_eq_true rfl⟩,
    false), (⟨109, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause697 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule698 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    T2Space X :=
    TopologyByExample.HomeoGroups.t0_admitsGroup_t2
private theorem clause698 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ (T2Space X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h1 ↦ Or.inr (@rule698 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies698 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause698 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule699 (X : Type u) [TopologicalSpace X] [T0Space X] [AlexandrovDiscrete X]
    [SecondCountableTopology X] :
    Countable X :=
    TopologyByExample.countable_of_alexandrovDiscrete_of_secondCountableTopology
private theorem clause699 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(AlexandrovDiscrete
    X) ∨ ¬(SecondCountableTopology X) ∨ (Countable X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (AlexandrovDiscrete X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr (@rule699 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies699 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause699 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule700 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.BihomogeneousSpace X] :
    T1Space X :=
    TopologyByExample.t0_bihomogeneous_t1
private theorem clause700 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.BihomogeneousSpace X) ∨ (T1Space X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BihomogeneousSpace X)).elim (fun h1 ↦ Or.inr (@rule700 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies700 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨12, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause700 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule701 (X : Type u) [TopologicalSpace X] [T0Space X] [NormalSpace X]
    [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_t0_normal_hasDispersionPoint_locallyConnected
private theorem clause701 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(NormalSpace X) ∨
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨ (CompletelyNormalSpace
    X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (LocallyConnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule701 X ‹TopologicalSpace
    X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies701 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause701 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule702 (X : Type u) [TopologicalSpace X] [T0Space X] [NormalSpace X]
    [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
    TopologyByExample.countablyMetacompactSpace_of_t0_normal_hasDispersionPoint_locallyConnected
private theorem clause702 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(NormalSpace X) ∨
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨
    (TopologyByExample.CountablyMetacompactSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (LocallyConnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule702 X ‹TopologicalSpace
    X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies702 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause702 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule703 (X : Type u) [TopologicalSpace X] [T0Space X] [NormalSpace X]
    [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.ScatteredSpace X :=
    TopologyByExample.scatteredSpace_of_t0_normal_hasDispersionPoint_locallyConnected
private theorem clause703 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(NormalSpace X) ∨
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨
    (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (LocallyConnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule703 X ‹TopologicalSpace
    X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies703 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause703 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule704 (X : Type u) [TopologicalSpace X] [T0Space X] [RegularSpace X] :
    T25Space X :=
    TopologyByExample.t25Space_of_t0Space_of_regularSpace
private theorem clause704 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(RegularSpace X) ∨
    (T25Space X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace X)).elim (fun h1 ↦
    Or.inr (@rule704 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies704 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause704 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule705 (X : Type u) [TopologicalSpace X] [T1Space X]
    [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    TopologyByExample.totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace
private theorem clause705 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule705 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies705 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause705 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule706 (X : Type u) [TopologicalSpace X] [T1Space X]
    [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    TopologyByExample.totallyPathDisconnectedSpace_of_t1Space_of_hasDispersionPoint
private theorem clause706 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    ¬(TopologyByExample.HasDispersionPoint X) ∨ (TopologyByExample.TotallyPathDisconnectedSpace X)
    :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h1 ↦ Or.inr (@rule706 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies706 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause706 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule707 (X : Type u) [TopologicalSpace X] [T1Space X] [FirstCountableTopology X]
    [TopologyByExample.AlmostDiscreteSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
    TopologyByExample.isCompletelyMetrizableSpace_of_almostDiscreteSpace
private theorem clause707 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    ¬(FirstCountableTopology X) ∨ ¬(TopologyByExample.AlmostDiscreteSpace X) ∨
    (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (FirstCountableTopology X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h2 ↦
    Or.inr (@rule707 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies707 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨5, of_decide_eq_true rfl⟩, false), (⟨24,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause707 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule708 (X : Type u) [TopologicalSpace X] [T1Space X] :
    TopologyByExample.DSpace X :=
    TopologyByExample.dSpace_of_t1Space
private theorem clause708 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    (TopologyByExample.DSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr (@rule708 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies708 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨43, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause708 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule709 (X : Type u) [TopologicalSpace X] [T1Space X] :
    R0Space X :=
    TopologyByExample.r0Space_of_t1Space
private theorem clause709 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨ (R0Space X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr (@rule709 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies709 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause709 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule710 (X : Type u) [TopologicalSpace X] [T1Space X] :
    TopologyByExample.TDSpace X :=
    TopologyByExample.tdSpace_of_t1Space
private theorem clause710 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    (TopologyByExample.TDSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr (@rule710 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies710 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨127, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause710 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule711 (X : Type u) [TopologicalSpace X] [T1Space X] :
    T0Space X :=
    inferInstance
private theorem clause711 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨ (T0Space X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr (@rule711 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies711 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause711 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule712 (X : Type u) [TopologicalSpace X] [T1Space X] (h2 : ∀ s : Set X,
    s.Infinite → ∃ x, AccPt x (𝓟 s)) :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_limitPointCompact h2
private theorem clause712 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨ ¬(∀ s : Set X,
    s.Infinite → ∃ x, AccPt x (𝓟 s)) ∨ (CountablyCompactSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s))).elim (fun h1 ↦ Or.inr (@rule712 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies712 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨81, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause712 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule713 (X : Type u) [TopologicalSpace X] [T1Space X] [LocallyConnectedSpace X]
    [TopologyByExample.BiconnectedSpace X] :
    PreirreducibleSpace X :=
    TopologyByExample.preirreducibleSpace_of_t1Space_of_locallyConnectedSpace_of_biconnectedSpace
private theorem clause713 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    ¬(LocallyConnectedSpace X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨ (PreirreducibleSpace X)
    :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyConnectedSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h2 ↦ Or.inr
    (@rule713 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies713 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨78,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause713 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule714 (X : Type u) [TopologicalSpace X] [T1Space X] [Nonempty X] :
    TopologyByExample.HasClosedPoint X :=
    TopologyByExample.hasClosedPoint_of_t1Space
private theorem clause714 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    (TopologyByExample.HasClosedPoint X) ∨ ¬(Nonempty X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.HasClosedPoint
    X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1
    (@rule714 X ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies714 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨67, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause714
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule715 (X : Type u) [TopologicalSpace X] [T1Space X]
    [TopologyByExample.WellFilteredSpace X] [TopologyByExample.CoherentSpace X]
    [LocallyCompactSpace X] :
    T2Space X :=
    TopologyByExample.t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact
private theorem clause715 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(TopologyByExample.CoherentSpace X) ∨
    ¬(LocallyCompactSpace X) ∨ (T2Space X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CoherentSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (LocallyCompactSpace
    X)).elim (fun h3 ↦ Or.inr (@rule715 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies715 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause715 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule716 (X : Type u) [TopologicalSpace X] [T2Space X] :
    TopologyByExample.KCSpace X :=
    TopologyByExample.kcSpace_of_t2Space
private theorem clause716 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    (TopologyByExample.KCSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr (@rule716 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies716 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨80, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause716 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule717 (X : Type u) [TopologicalSpace X] [T2Space X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.soberSpace_of_t2Space
private theorem clause717 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr (@rule717 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies717 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause717 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule718 (X : Type u) [TopologicalSpace X] [T2Space X] :
    T1Space X :=
    inferInstance
private theorem clause718 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ (T1Space X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr (@rule718 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies718 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause718 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule719 (X : Type u) [TopologicalSpace X] [T2Space X]
    [TopologyByExample.RadialSpace X] [TopologicalSpace.SeparableSpace X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.t2_radial_separable_cardAtMostContinuum
private theorem clause719 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(TopologyByExample.RadialSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨ (Cardinal.mk X ≤
    Cardinal.continuum) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.RadialSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h2 ↦
    Or.inr (@rule719 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies719 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause719 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule720 (X : Type u) [TopologicalSpace X] [T2Space X] [SequentialSpace X]
    [TopologyByExample.WeightAtMostContinuum X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.t2_sequential_weightAtMostContinuum_cardAtMostContinuum
private theorem clause720 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨ ¬(SequentialSpace X)
    ∨ ¬(TopologyByExample.WeightAtMostContinuum X) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (SequentialSpace X)).elim (fun h1
    ↦ Or.inr ((Classical.em (TopologyByExample.WeightAtMostContinuum X)).elim (fun h2 ↦ Or.inr
    (@rule720 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies720 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨114, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause720 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule721 (X : Type u) [TopologicalSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [WeaklyLocallyCompactSpace X] :
    ZeroDimensionalSpace X :=
    inferInstance
private theorem clause721 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(TotallyDisconnectedSpace X) ∨ ¬(WeaklyLocallyCompactSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (TotallyDisconnectedSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace X)).elim (fun h2 ↦ Or.inr
    (@rule721 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies721 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause721 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule722 (X : Type u) [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace
    X] :
    RegularSpace X :=
    inferInstance
private theorem clause722 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (RegularSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule722 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies722 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause722 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule723 (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.HasCountableDispersionSet X :=
    inferInstance
private theorem clause723 (X : Type u) [TopologicalSpace X] : ¬(TotallyDisconnectedSpace X) ∨
    (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule723 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies723 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause723 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule724 (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.HasCountableDispersionSet X :=
    TopologyByExample.PolishSpaces.totallyDisconnected_hasCountableDispersionSet
private theorem clause724 (X : Type u) [TopologicalSpace X] : ¬(TotallyDisconnectedSpace X) ∨
    (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule724 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies724 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause724 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule725 (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.PunctiformSpace X :=
    TopologyByExample.PolishSpaces.totallyDisconnected_punctiform
private theorem clause725 (X : Type u) [TopologicalSpace X] : ¬(TotallyDisconnectedSpace X) ∨
    (TopologyByExample.PunctiformSpace X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule725 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies725 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause725 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule726 (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    T1Space X :=
    inferInstance
private theorem clause726 (X : Type u) [TopologicalSpace X] : ¬(TotallyDisconnectedSpace X) ∨
    (T1Space X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule726 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies726 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause726 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule727 (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    inferInstance
private theorem clause727 (X : Type u) [TopologicalSpace X] : ¬(TotallyDisconnectedSpace X) ∨
    (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule727 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies727 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause727 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule728 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.TotallyPathDisconnectedSpace X] :
    T1Space X :=
    inferInstance
private theorem clause728 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (T1Space X) :=
  (Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule728
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies728 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨135, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause728 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule729 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.TotallyPathDisconnectedSpace X] [LocallyPathConnectedSpace X] :
    DiscreteTopology X :=
    TopologyByExample.TotallyPathDisconnectedSpace.discreteTopology
private theorem clause729 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.TotallyPathDisconnectedSpace X) ∨ ¬(LocallyPathConnectedSpace X) ∨
    (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (LocallyPathConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule729 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies729 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨135, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause729 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule730 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.TotallyPathDisconnectedSpace X] [TopologyByExample.PathPreconnectedSpace X]
    :
    Subsingleton X :=
    TopologyByExample.TotallyPathDisconnectedSpace.subsingleton
private theorem clause730 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.TotallyPathDisconnectedSpace X) ∨ ¬(TopologyByExample.PathPreconnectedSpace
    X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule730 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies730 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨135, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause730 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule731 (X : Type u) [TopologicalSpace X] [TotallySeparatedSpace X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
    inferInstance
private theorem clause731 (X : Type u) [TopologicalSpace X] : ¬(TotallySeparatedSpace X) ∨
    (TopologyByExample.FunctionallyHausdorffSpace X) :=
  (Classical.em (TotallySeparatedSpace X)).elim (fun h0 ↦ Or.inr (@rule731 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies731 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause731 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule732 (X : Type u) [TopologicalSpace X] [TotallySeparatedSpace X] :
    T2Space X :=
    inferInstance
private theorem clause732 (X : Type u) [TopologicalSpace X] : ¬(TotallySeparatedSpace X) ∨
    (T2Space X) :=
  (Classical.em (TotallySeparatedSpace X)).elim (fun h0 ↦ Or.inr (@rule732 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies732 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause732 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule733 (X : Type u) [TopologicalSpace X] [TotallySeparatedSpace X] :
    TotallyDisconnectedSpace X :=
    inferInstance
private theorem clause733 (X : Type u) [TopologicalSpace X] : ¬(TotallySeparatedSpace X) ∨
    (TotallyDisconnectedSpace X) :=
  (Classical.em (TotallySeparatedSpace X)).elim (fun h0 ↦ Or.inr (@rule733 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies733 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause733 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule734 (X : Type u) [TopologicalSpace X] [TotallySeparatedSpace X] :
    T25Space X :=
    inferInstance
private theorem clause734 (X : Type u) [TopologicalSpace X] : ¬(TotallySeparatedSpace X) ∨
    (T25Space X) :=
  (Classical.em (TotallySeparatedSpace X)).elim (fun h0 ↦ Or.inr (@rule734 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies734 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨141, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause734 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule735 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_ultraconnected_biconnected_not_dispersion h3
private theorem clause735 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨
    (TopologyByExample.HasDispersionPoint X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr (@rule735 X
    ‹TopologicalSpace X› h0 h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies735 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause735 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule736 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    Finite X :=
    TopologyByExample.finite_of_ultraconnected_biconnected_not_dispersion h3
private theorem clause736 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨
    (TopologyByExample.HasDispersionPoint X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr (@rule736 X
    ‹TopologicalSpace X› h0 h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies736 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause736 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule737 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.CountablyMetacompactSpace X] :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_ultraconnectedSpace_of_countablyMetacompactSpace
private theorem clause737 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.CountablyMetacompactSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyMetacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule737 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies737 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause737 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule738 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.HasDispersionPoint X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_ultraconnectedSpace_of_hasDispersionPoint
private theorem clause738 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.HasDispersionPoint X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h1 ↦ Or.inr (@rule738 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies738 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause738 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule739 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.HasClosedPoint X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_ultraconnectedSpace_of_hasClosedPoint
private theorem clause739 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.HasClosedPoint X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasClosedPoint X)).elim (fun h1 ↦ Or.inr (@rule739 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies739 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨67, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause739 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule740 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
    TopologyByExample.limitPointCompact_of_ultraconnectedSpace
private theorem clause740 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule740 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies740 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨81, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause740 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule741 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] :
    NormalSpace X :=
    inferInstance
private theorem clause741 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ (NormalSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule741 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies741 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause741 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule742 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] :
    TopologyByExample.PathPreconnectedSpace X :=
    inferInstance
private theorem clause742 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule742 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies742 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause742 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule743 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] :
    TopologyByExample.StronglyConnectedSpace X :=
    inferInstance
private theorem clause743 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule743 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies743 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨123, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause743 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule744 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_ultraconnected_locallyArcConnected
private theorem clause744 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨
    (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule744 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies744 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause744 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule745 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [TopologyByExample.MetacompactSpace X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_ultraconnectedSpace_of_metacompactSpace
private theorem clause745 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(TopologyByExample.MetacompactSpace X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.MetacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule745 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies745 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨89, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause745 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule746 (X : Type u) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace
    X] [R0Space X] :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_ultraconnectedSpace_of_r0Space
private theorem clause746 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ ¬(R0Space X) ∨ (IndiscreteTopology X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (R0Space X)).elim (fun h1 ↦ Or.inr (@rule746 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies746 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause746 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule747 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.UniqueSequentialLimitsSpace X] :
    T1Space X :=
    TopologyByExample.t1Space_of_uniqueSequentialLimitsSpace
private theorem clause747 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UniqueSequentialLimitsSpace X) ∨ (T1Space X) :=
  (Classical.em (TopologyByExample.UniqueSequentialLimitsSpace X)).elim (fun h0 ↦ Or.inr (@rule747
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies747 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨139, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause747 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule748 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.UniquelyHomogeneousSpace X]
    [TopologyByExample.HomeomorphismFixedPointProperty X] :
    Subsingleton X :=
    TopologyByExample.HomeoGroups.uniquelyHomogeneous_hfpp_subsingleton
private theorem clause748 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomeomorphismFixedPointProperty X)).elim (fun h1 ↦ Or.inr
    (@rule748 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies748 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨140, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause748 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule749 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.UniquelyHomogeneousSpace X] :
    TopologyByExample.HomogeneousSpace X :=
    TopologyByExample.HomeoGroups.uniquelyHomogeneous_homogeneous
private theorem clause749 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨ (TopologyByExample.HomogeneousSpace X) :=
  (Classical.em (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h0 ↦ Or.inr (@rule749 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies749 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨140, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause749 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
