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
open Set Filter Topology Cardinal CWComplexes

private theorem rule125 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [DiscreteTopology
    X] [TopologyByExample.HasIsolatedPoint X] :
    TopologyByExample.HasDispersionPoint X :=
    TopologyByExample.PolishSpaces.connected_discrete_isolated_dispersionPoint
private theorem clause125 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(DiscreteTopology X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨
    (TopologyByExample.HasDispersionPoint X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h2 ↦
    Or.inr (@rule125 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies125 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨69,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause125 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule126 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [DiscreteTopology
    X] [TopologyByExample.HasIsolatedPoint X] :
    TopologyByExample.FixedPointProperty X :=
    TopologyByExample.PolishSpaces.connected_discrete_isolated_fpp
private theorem clause126 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(DiscreteTopology X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨
    (TopologyByExample.FixedPointProperty X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h2 ↦
    Or.inr (@rule126 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies126 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨61,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause126 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule127 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [DiscreteTopology
    X] [TopologyByExample.HasIsolatedPoint X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.PolishSpaces.connected_discrete_isolated_group
private theorem clause127 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(DiscreteTopology X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h2 ↦
    Or.inr (@rule127 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies127 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨3,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause127 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule128 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.PolishSpaces.connected_embeddableInRealLine_linearlyOrderable
private theorem clause128 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (∃ o : LinearOrder X, @OrderTopology X _
    o.toPreorder) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule128 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies128 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause128 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule129 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] :
    LocallyCompactSpace X :=
    TopologyByExample.PolishSpaces.connected_embeddableInRealLine_locallyCompact
private theorem clause129 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule129 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies129 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause129 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule130 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] :
    LocallyConnectedSpace X :=
    TopologyByExample.PolishSpaces.connected_embeddableInRealLine_locallyConnected
private theorem clause130 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (LocallyConnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule130 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies130 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause130 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule131 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] (h2 : Cardinal.mk
    X < Cardinal.continuum) :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_preconnectedSpace_of_cardinalityLessThanContinuum h2
private theorem clause131 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(Cardinal.mk X < Cardinal.continuum) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Cardinal.mk X <
    Cardinal.continuum)).elim (fun h1 ↦ Or.inr (@rule131 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies131 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause131 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule132 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] (h2 : ∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) [TopologicalSpace.SeparableSpace X] :
    TopologyByExample.EmbeddableInRealLine X :=
    TopologyByExample.PolishSpaces.connected_linearlyOrderable_separable_embeddableInRealLine h2
private theorem clause132 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨ ¬(∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    (TopologyByExample.EmbeddableInRealLine X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h2 ↦ Or.inr (@rule132 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies132 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause132 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule133 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] [T2Space X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_preconnected_locallyArcConnected
private theorem clause133 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ ¬(T2Space X) ∨
    (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space
    X)).elim (fun h2 ↦ Or.inr (@rule133 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies133 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨7,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause133 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule134 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyCompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    SigmaCompactSpace X :=
    TopologyByExample.connected_locallyCompact_metrizable_sigmaCompact
private theorem clause134 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(LocallyCompactSpace X) ∨ ¬(TopologicalSpace.MetrizableSpace X) ∨ (SigmaCompactSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h2 ↦
    Or.inr (@rule134 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies134 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause134 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule135 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] [TopologyByExample.CountableDenseHomogeneousSpace
    X] :
    TopologyByExample.BihomogeneousSpace X :=
    TopologyByExample.PolishSpaces.connected_locallyCompact_polish_cdh_bihomogeneous
private theorem clause135 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(PreconnectedSpace X) ∨ ¬(LocallyCompactSpace X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (TopologyByExample.BihomogeneousSpace
    X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun
    h3 ↦ Or.inr ((Classical.em (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h4 ↦
    Or.inr (@rule135 X ‹TopologicalSpace X› h0 h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies135 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause135 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule136 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] [TopologyByExample.CountableDenseHomogeneousSpace
    X] :
    LocallyConnectedSpace X :=
    TopologyByExample.PolishSpaces.connected_locallyCompact_polish_cdh_locallyConnected
private theorem clause136 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(PreconnectedSpace X) ∨ ¬(LocallyCompactSpace X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (LocallyConnectedSpace X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun
    h3 ↦ Or.inr ((Classical.em (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h4 ↦
    Or.inr (@rule136 X ‹TopologicalSpace X› h0 h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies136 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause136 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule137 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace
private theorem clause137 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(LocallyConnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyConnectedSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦
    Or.inr (@rule137 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies137 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause137 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule138 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyPathConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.pathPreconnectedSpace_of_locallyPathConnectedSpace
private theorem clause138 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(LocallyPathConnectedSpace X) ∨ (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyPathConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule138 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies138 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause138 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule139 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] [Nonempty X] :
    ContractibleSpace X :=
    TopologyByExample.PolishSpaces.connected_nonempty_embeddableInRealLine_contractible
private theorem clause139 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (ContractibleSpace X) ∨ ¬(Nonempty X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (ContractibleSpace X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun h3 ↦
    False.elim (h2 (@rule139 X ‹TopologicalSpace X› h0 h1 h3))) id)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies139 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_false (P := proposition X)) h)) h)) (clause139 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule140 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] (h2 : ∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) [TopologicalSpace.SeparableSpace X] [Nonempty
    X] :
    ContractibleSpace X :=
    TopologyByExample.PolishSpaces.connected_nonempty_linearlyOrderable_separable_contractible h2
private theorem clause140 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨ ¬(∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    (ContractibleSpace X) ∨ ¬(Nonempty X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (ContractibleSpace
    X)).elim Or.inl (fun h3 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun h4 ↦ False.elim (h3
    (@rule140 X ‹TopologicalSpace X› h0 h1 h2 h4))) id)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies140 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause140 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule141 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [SecondCountableTopology X] [BaireSpace X] [TopologyByExample.CountableDenseHomogeneousSpace X]
    :
    TopologyByExample.HomogeneousSpace X :=
    PolishSpaces.connected_secondCountable_baire_countableDenseHomogeneous_homogeneous
private theorem clause141 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(SecondCountableTopology X) ∨ ¬(BaireSpace X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (TopologyByExample.HomogeneousSpace X)
    :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (BaireSpace X)).elim (fun h2
    ↦ Or.inr ((Classical.em (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h3 ↦
    Or.inr (@rule141 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies141 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨33,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause141 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule142 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [T1Space X]
    [TopologyByExample.HasIsolatedPoint X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.connected_t1_hasIsolatedPoint_subsingleton
private theorem clause142 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨ ¬(T1Space
    X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨ (Subsingleton X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h2 ↦ Or.inr
    (@rule142 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies142 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause142 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule143 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [T2Space X]
    [TopologyByExample.PunctiformSpace X] (h4 : ¬(TopologyByExample.NowhereLocallyCompactSpace X))
    :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton h4
private theorem clause143 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨ ¬(T2Space
    X) ∨ ¬(TopologyByExample.PunctiformSpace X) ∨ (TopologyByExample.NowhereLocallyCompactSpace X)
    ∨ (Subsingleton X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.PunctiformSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (TopologyByExample.NowhereLocallyCompactSpace X)).elim Or.inl (fun h3 ↦ Or.inr
    (@rule143 X ‹TopologicalSpace X› h0 h1 h2 h3)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies143 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause143 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule144 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TotallyDisconnectedSpace X] :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_preconnectedSpace
private theorem clause144 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TotallyDisconnectedSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule144 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies144 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause144 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule145 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TotallyDisconnectedSpace X] :
    Subsingleton X :=
    subsingleton_of_preconnected_totallyDisconnected
private theorem clause145 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TotallyDisconnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule145 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies145 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause145 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule146 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [ZeroDimensionalSpace X] :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_preconnectedSpace
private theorem clause146 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (IndiscreteTopology X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace
    X)).elim (fun h1 ↦ Or.inr (@rule146 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies146 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause146 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule147 (X : Type u) [TopologicalSpace X] [TopologyByExample.ContainsBetaNat X] :
    ¬(Cardinal.mk X ≤ Cardinal.continuum) :=
    TopologyByExample.CompactHausdorff.containsBetaNat_not_cardinalityAtMostContinuum
private theorem clause147 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ContainsBetaNat
    X) ∨ ¬(Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (TopologyByExample.ContainsBetaNat X)).elim (fun h0 ↦ Or.inr (@rule147 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies147 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨28, of_decide_eq_true rfl⟩,
    false), (⟨15, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause147 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule148 (X : Type u) [TopologicalSpace X] [TopologyByExample.ContainsBetaNat X] :
    ¬(CompletelyNormalSpace X) :=
    TopologyByExample.CompactHausdorff.containsBetaNat_not_completelyNormal
private theorem clause148 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ContainsBetaNat
    X) ∨ ¬(CompletelyNormalSpace X) :=
  (Classical.em (TopologyByExample.ContainsBetaNat X)).elim (fun h0 ↦ Or.inr (@rule148 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies148 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨28, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause148 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule149 (X : Type u) [TopologicalSpace X] [TopologyByExample.ContainsBetaNat X] :
    ¬(TopologyByExample.CountablyTightSpace X) :=
    TopologyByExample.CompactHausdorff.containsBetaNat_not_countablyTight
private theorem clause149 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ContainsBetaNat
    X) ∨ ¬(TopologyByExample.CountablyTightSpace X) :=
  (Classical.em (TopologyByExample.ContainsBetaNat X)).elim (fun h0 ↦ Or.inr (@rule149 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies149 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨28, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause149 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule150 (X : Type u) [TopologicalSpace X] [TopologyByExample.ContainsBetaNat X]
    [T2Space X] :
    ¬(SeqCompactSpace X) :=
    TopologyByExample.CompactHausdorff.containsBetaNat_t2_not_seqCompact
private theorem clause150 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ContainsBetaNat
    X) ∨ ¬(T2Space X) ∨ ¬(SeqCompactSpace X) :=
  (Classical.em (TopologyByExample.ContainsBetaNat X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T2Space X)).elim (fun h1 ↦ Or.inr (@rule150 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies150 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨28, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause150
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule151 (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    TopologyByExample.AcyclicSpace X :=
    TopologyByExample.CWComplexes.contractible_acyclic
private theorem clause151 (X : Type u) [TopologicalSpace X] : ¬(ContractibleSpace X) ∨
    (TopologyByExample.AcyclicSpace X) :=
  (Classical.em (ContractibleSpace X)).elim (fun h0 ↦ Or.inr (@rule151 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies151 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨29, of_decide_eq_true rfl⟩,
    false), (⟨2, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause151 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule152 (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    TopologyByExample.AsphericalSpace X :=
    TopologyByExample.CWComplexes.contractible_aspherical
private theorem clause152 (X : Type u) [TopologicalSpace X] : ¬(ContractibleSpace X) ∨
    (TopologyByExample.AsphericalSpace X) :=
  (Classical.em (ContractibleSpace X)).elim (fun h0 ↦ Or.inr (@rule152 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies152 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨29, of_decide_eq_true rfl⟩,
    false), (⟨8, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause152 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule153 (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.PolishSpaces.contractible_pathPreconnected
private theorem clause153 (X : Type u) [TopologicalSpace X] : ¬(ContractibleSpace X) ∨
    (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (ContractibleSpace X)).elim (fun h0 ↦ Or.inr (@rule153 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies153 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨29, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause153 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule154 (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    TopologyByExample.RationallyAcyclicSpace X :=
    TopologyByExample.CWComplexes.contractible_rationallyAcyclic
private theorem clause154 (X : Type u) [TopologicalSpace X] : ¬(ContractibleSpace X) ∨
    (TopologyByExample.RationallyAcyclicSpace X) :=
  (Classical.em (ContractibleSpace X)).elim (fun h0 ↦ Or.inr (@rule154 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies154 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨29, of_decide_eq_true rfl⟩,
    false), (⟨104, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause154 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule155 (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    SimplyConnectedSpace X :=
    TopologyByExample.CWComplexes.contractible_simplyConnected
private theorem clause155 (X : Type u) [TopologicalSpace X] : ¬(ContractibleSpace X) ∨
    (SimplyConnectedSpace X) :=
  (Classical.em (ContractibleSpace X)).elim (fun h0 ↦ Or.inr (@rule155 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies155 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨29, of_decide_eq_true rfl⟩,
    false), (⟨120, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause155 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule156 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X]
    [PreconnectedSpace X] (h3 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_preconnected_linearlyOrderable_separable h3
private theorem clause156 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ ¬(PreconnectedSpace X) ∨ ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h2 ↦ Or.inr (@rule156 X ‹TopologicalSpace X› h0 h1
    h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies156 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause156 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule157 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X] :
    CompactSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_compact
private theorem clause157 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule157 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies157 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause157 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule158 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X] :
    FrechetUrysohnSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_frechetUrysohn
private theorem clause158 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ (FrechetUrysohnSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule158 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies158 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨62, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause158 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule159 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X] :
    T2Space X :=
    TopologyByExample.CompactHausdorff.corsonCompact_t2
private theorem clause159 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ (T2Space X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule159 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies159 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause159 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule160 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X]
    (h2 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_linearlyOrderable_metrizable h2
private theorem clause160 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ ¬(∃ o : LinearOrder X, @OrderTopology X _
    o.toPreorder) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o
    : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr (@rule160 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies160 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause160 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule161 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X]
    [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.EberleinCompactSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_scattered_eberleinCompact
private theorem clause161 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.EberleinCompactSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule161 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies161 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause161 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule162 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X]
    [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.corsonCompact_separable_metrizable
private theorem clause162 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr (@rule162 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies162 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause162 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule163 (X : Type u) [TopologicalSpace X] [TopologyByExample.CorsonCompactSpace X]
    [TopologyByExample.WeightAtMostContinuum X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.corsonCompact_weightAtMostContinuum_cardAtMostContinuum
private theorem clause163 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CorsonCompactSpace X) ∨ ¬(TopologyByExample.WeightAtMostContinuum X) ∨
    (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (TopologyByExample.CorsonCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WeightAtMostContinuum X)).elim (fun h1 ↦ Or.inr (@rule163 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies163 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause163 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule164 (X : Type u) [TopologicalSpace X] [Countable X]
    [TopologyByExample.ArcConnectedSpace X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_countable_of_arcConnectedSpace
private theorem clause164 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.ArcConnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule164 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies164 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause164 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule165 (X : Type u) [TopologicalSpace X] [Countable X] [TopologyByExample.CSpace
    X] [TopologyByExample.DSpace X] :
    TopologyByExample.BSpace X :=
    TopologyByExample.bSpace_of_countable_of_cSpace_of_dSpace
private theorem clause165 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.CSpace X) ∨ ¬(TopologyByExample.DSpace X) ∨ (TopologyByExample.BSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.CSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.DSpace X)).elim (fun h2 ↦ Or.inr
    (@rule165 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies165 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨9,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause165 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule166 (X : Type u) [TopologicalSpace X] [Countable X] [TopologyByExample.CSpace
    X] :
    SecondCountableTopology X :=
    TopologyByExample.secondCountableTopology_of_countable_of_cSpace
private theorem clause166 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.CSpace X) ∨ (SecondCountableTopology X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.CSpace
    X)).elim (fun h1 ↦ Or.inr (@rule166 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies166 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause166 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule167 (X : Type u) [TopologicalSpace X] (h1 : ∀ S : Set (Set X), (∀ s ∈ S,
    IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) [DiscreteTopology X] :
    Countable X :=
    TopologyByExample.countable_of_ccc_of_discreteTopology h1
private theorem clause167 (X : Type u) [TopologicalSpace X] : ¬(∀ S : Set (Set X), (∀ s ∈ S,
    IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ ¬(DiscreteTopology X) ∨
    (Countable X) :=
  (Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology X)).elim (fun h1 ↦ Or.inr
    (@rule167 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies167 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨32, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause167 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule168 (X : Type u) [TopologicalSpace X] (h1 : ∀ S : Set (Set X), (∀ s ∈ S,
    IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    SecondCountableTopology X :=
    TopologyByExample.secondCountableTopology_of_sigmaLocallyFiniteBase_of_ccc h1
private theorem clause168 (X : Type u) [TopologicalSpace X] : ¬(∀ S : Set (Set X), (∀ s ∈ S,
    IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (SecondCountableTopology X) :=
  (Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.SigmaLocallyFiniteBase
    X)).elim (fun h1 ↦ Or.inr (@rule168 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies168 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨32, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause168 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule169 (X : Type u) [TopologicalSpace X] [Countable X] [CompletelyRegularSpace X] :
    ZeroDimensionalSpace X :=
    inferInstance
private theorem clause169 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(CompletelyRegularSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompletelyRegularSpace
    X)).elim (fun h1 ↦ Or.inr (@rule169 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies169 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause169 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule170 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [CompletelyNormalSpace X] [TopologyByExample.CountableDimensionalSpace X] :
    TopologyByExample.WeaklyInfiniteDimensionalSpace X :=
    PolishSpaces.countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional
private theorem clause170 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(CompletelyNormalSpace X) ∨ ¬(TopologyByExample.CountableDimensionalSpace X) ∨
    (TopologyByExample.WeaklyInfiniteDimensionalSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyNormalSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDimensionalSpace X)).elim (fun h2 ↦ Or.inr (@rule170 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies170 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, false), (⟨142,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause170 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule171 (X : Type u) [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    SecondCountableTopology X :=
    inferInstance
private theorem clause171 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(FirstCountableTopology X) ∨ (SecondCountableTopology X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (FirstCountableTopology
    X)).elim (fun h1 ↦ Or.inr (@rule171 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies171 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause171 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule172 (X : Type u) [TopologicalSpace X] [Countable X]
    [TopologyByExample.FunctionallyHausdorffSpace X] :
    TopologyByExample.SubmetrizableSpace X :=
    TopologyByExample.submetrizableSpace_of_countable_of_functionallyHausdorffSpace
private theorem clause172 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.FunctionallyHausdorffSpace X) ∨ (TopologyByExample.SubmetrizableSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FunctionallyHausdorffSpace X)).elim (fun h1 ↦ Or.inr (@rule172 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies172 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause172 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule173 (X : Type u) [TopologicalSpace X] [Countable X] :
    Cardinal.mk X < Cardinal.continuum :=
    TopologyByExample.countable_cardinalityLessThanContinuum
private theorem clause173 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ (Cardinal.mk X <
    Cardinal.continuum) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule173 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies173 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause173 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule174 (X : Type u) [TopologicalSpace X] [Countable X] :
    TopologyByExample.HasCountableDispersionSet X :=
    inferInstance
private theorem clause174 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule174 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies174 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause174 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule175 (X : Type u) [TopologicalSpace X] [Countable X] :
    HereditarilyLindelofSpace X :=
    TopologyByExample.hereditarilyLindelofSpace_of_countable
private theorem clause175 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    (HereditarilyLindelofSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule175 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies175 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨73, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause175 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule176 (X : Type u) [TopologicalSpace X] [Countable X] :
    TopologyByExample.HereditarilySeparableSpace X :=
    TopologyByExample.CompactHausdorff.countable_hereditarilySeparable
private theorem clause176 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    (TopologyByExample.HereditarilySeparableSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule176 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies176 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨75, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause176 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule177 (X : Type u) [TopologicalSpace X] [Countable X] :
    LindelofSpace X :=
    inferInstance
private theorem clause177 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ (LindelofSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule177 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies177 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause177 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule178 (X : Type u) [TopologicalSpace X] [Countable X] :
    TopologicalSpace.SeparableSpace X :=
    inferInstance
private theorem clause178 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule178 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies178 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause178 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule179 (X : Type u) [TopologicalSpace X] [Countable X] :
    SigmaCompactSpace X :=
    TopologyByExample.sigmaCompactSpace_of_countable
private theorem clause179 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ (SigmaCompactSpace
    X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr (@rule179 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies179 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause179 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule180 (X : Type u) [TopologicalSpace X] [Countable X] [LocallyCompactSpace X]
    [T2Space X] :
    SecondCountableTopology X :=
    TopologyByExample.secondCountableTopology_of_countable_of_locallyCompact_of_t2
private theorem clause180 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(LocallyCompactSpace X) ∨ ¬(T2Space X) ∨ (SecondCountableTopology X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦ Or.inr (@rule180 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies180 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause180 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule181 (X : Type u) [TopologicalSpace X] [Countable X] [LocallyCompactSpace X]
    [T2Space X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_countable_of_locallyCompact_of_t2
private theorem clause181 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(LocallyCompactSpace X) ∨ ¬(T2Space X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦ Or.inr (@rule181 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies181 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause181 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule182 (X : Type u) [TopologicalSpace X] [Countable X] (h2 : ¬(DiscreteTopology
    X)) :
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) :=
    TopologyByExample.HomeoGroups.countable_not_discrete_not_cdh h2
private theorem clause182 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ (DiscreteTopology
    X) ∨ ¬(TopologyByExample.CountableDenseHomogeneousSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology X)).elim
    Or.inl (fun h1 ↦ Or.inr (@rule182 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies182 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause182
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule183 (X : Type u) [TopologicalSpace X] [Countable X]
    [TopologyByExample.SoberSpace X] [LocallyCompactSpace X] [TopologyByExample.CoherentSpace X] :
    SecondCountableTopology X :=
    TopologyByExample.countable_sober_locallyCompact_coherent_secondCountable
private theorem clause183 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.SoberSpace X) ∨ ¬(LocallyCompactSpace X) ∨
    ¬(TopologyByExample.CoherentSpace X) ∨ (SecondCountableTopology X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologyByExample.SoberSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (TopologyByExample.CoherentSpace X)).elim (fun h3 ↦ Or.inr (@rule183 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies183 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨19,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause183 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule184 (X : Type u) [TopologicalSpace X] [Countable X] [T1Space X] :
    TopologyByExample.MetacompactSpace X :=
    TopologyByExample.metacompactSpace_of_countable_of_t1Space
private theorem clause184 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.MetacompactSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦
    Or.inr (@rule184 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies184 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause184 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule185 (X : Type u) [TopologicalSpace X] [Countable X] [T1Space X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    inferInstance
private theorem clause185 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦
    Or.inr (@rule185 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies185 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause185 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule186 (X : Type u) [TopologicalSpace X] [Countable X] [T1Space X]
    [TopologicalSpace.NoetherianSpace X] [BaireSpace X] :
    Finite X :=
    TopologyByExample.finite_of_countable_of_t1_of_noetherian_of_baire
private theorem clause186 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ ¬(T1Space X) ∨
    ¬(TopologicalSpace.NoetherianSpace X) ∨ ¬(BaireSpace X) ∨ (Finite X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (BaireSpace X)).elim (fun h3 ↦ Or.inr (@rule186 X ‹TopologicalSpace X› h0 h1 h2
    h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies186 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause186 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule187 (X : Type u) [TopologicalSpace X] [Countable X] [T1Space X] [NormalSpace
    X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.perfectlyNormalSpace_of_countable
private theorem clause187 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ ¬(T1Space X) ∨
    ¬(NormalSpace X) ∨ (PerfectlyNormalSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (NormalSpace X)).elim (fun h2 ↦ Or.inr (@rule187 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies187 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause187 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule188 (X : Type u) [TopologicalSpace X] [Countable X] [T1Space X] (h3 : ¬
    IsMeagre (Set.univ : Set X)) :
    TopologyByExample.HasIsolatedPoint X :=
    TopologyByExample.hasIsolatedPoint_of_countable_of_not_isMeagre_univ h3
private theorem clause188 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨ ¬(T1Space X) ∨ ¬(¬
    IsMeagre (Set.univ : Set X)) ∨ (TopologyByExample.HasIsolatedPoint X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (¬ IsMeagre (Set.univ : Set X))).elim (fun h2 ↦ Or.inr (@rule188 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies188 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, false), (⟨70,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause188 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule189 (X : Type u) [TopologicalSpace X] [Countable X]
    [TopologyByExample.WellFilteredSpace X] [LocallyCompactSpace X] :
    PrespectralSpace X :=
    TopologyByExample.prespectralSpace_of_countable_of_wellFiltered_of_locallyCompact
private theorem clause189 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(LocallyCompactSpace X) ∨ (PrespectralSpace X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim (fun h2 ↦ Or.inr (@rule189 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies189 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause189 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule190 (X : Type u) [TopologicalSpace X] [Countable X]
    [TopologyByExample.WellFilteredSpace X] [LocallyCompactSpace X] :
    FirstCountableTopology X :=
    OpenProblemTheorems.firstCountableTopology_of_countable_wellFiltered_locallyCompact
private theorem clause190 (X : Type u) [TopologicalSpace X] : ¬(Countable X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(LocallyCompactSpace X) ∨ (FirstCountableTopology
    X) :=
  (Classical.em (Countable X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim (fun h2 ↦ Or.inr (@rule190 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies190 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause190 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule191 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X]
    [TopologyByExample.FullyT4Space X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_countablyCompactSpace_of_fullyT4Space
private theorem clause191 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    ¬(TopologyByExample.FullyT4Space X) ∨ (CompactSpace X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FullyT4Space X)).elim (fun h1 ↦ Or.inr (@rule191 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies191 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause191 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule192 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
    inferInstance
private theorem clause192 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    (TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule192 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies192 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause192 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule193 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
    TopologyByExample.limitPointCompact_of_countablyCompactSpace
private theorem clause193 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨ (∀ s :
    Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule193 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies193 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨81, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause193 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule194 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X] :
    TopologyByExample.PseudocompactSpace X :=
    inferInstance
private theorem clause194 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    (TopologyByExample.PseudocompactSpace X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule194 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies194 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause194 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule195 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X]
    [PerfectlyNormalSpace X] :
    FirstCountableTopology X :=
    TopologyByExample.firstCountableTopology_of_countablyCompactSpace_of_perfectlyNormalSpace
private theorem clause195 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    ¬(PerfectlyNormalSpace X) ∨ (FirstCountableTopology X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PerfectlyNormalSpace X)).elim (fun h1 ↦ Or.inr (@rule195 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies195 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause195 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule196 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X] [RegularSpace
    X] :
    BaireSpace X :=
    TopologyByExample.baireSpace_of_countablyCompactSpace_of_regularSpace
private theorem clause196 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    ¬(RegularSpace X) ∨ (BaireSpace X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace
    X)).elim (fun h1 ↦ Or.inr (@rule196 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies196 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause196 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule197 (X : Type u) [TopologicalSpace X] [CountablyCompactSpace X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    SecondCountableTopology X :=
    TopologyByExample.secondCountableTopology_of_sigmaLocallyFiniteBase_of_countablyCompactSpace
private theorem clause197 (X : Type u) [TopologicalSpace X] : ¬(CountablyCompactSpace X) ∨
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (SecondCountableTopology X) :=
  (Classical.em (CountablyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h1 ↦ Or.inr (@rule197 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies197 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause197 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule198 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.CountablyParacompactSpace X] [PreirreducibleSpace X] :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_countablyParacompactSpace_of_preirreducibleSpace
private theorem clause198 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CountablyParacompactSpace X) ∨ ¬(PreirreducibleSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (TopologyByExample.CountablyParacompactSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (PreirreducibleSpace X)).elim (fun h1 ↦ Or.inr (@rule198 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies198 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨41, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause198 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule199 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.CountablyParacompactSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
    inferInstance
private theorem clause199 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CountablyParacompactSpace X) ∨ (TopologyByExample.CountablyMetacompactSpace
    X) :=
  (Classical.em (TopologyByExample.CountablyParacompactSpace X)).elim (fun h0 ↦ Or.inr (@rule199 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies199 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨41, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause199 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule200 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [ContractibleSpace X] :
    TopologyByExample.FixedPointProperty X :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_contractible_fixedPointProperty
private theorem clause200 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(ContractibleSpace X) ∨ (TopologyByExample.FixedPointProperty X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (ContractibleSpace X)).elim (fun h4 ↦ Or.inr (@rule200 X ‹TopologicalSpace X› h0
    h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies200 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause200 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule201 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.EulerCharacteristicZeroSpace X] :
    TopologyByExample.AbelianFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_eulerZero_abelianPi1
private theorem clause201 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.EulerCharacteristicZeroSpace X) ∨
    (TopologyByExample.AbelianFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.EulerCharacteristicZeroSpace X)).elim (fun h4 ↦ Or.inr
    (@rule201 X ‹TopologicalSpace X› h0 h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies201 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause201 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule202 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.EulerCharacteristicZeroSpace X] :
    ¬(SimplyConnectedSpace X) :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_eulerZero_not_simplyConnected
private theorem clause202 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.EulerCharacteristicZeroSpace X) ∨ ¬(SimplyConnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.EulerCharacteristicZeroSpace X)).elim (fun h4 ↦ Or.inr
    (@rule202 X ‹TopologicalSpace X› h0 h1 h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies202 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true
    rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h))
    h)) (clause202 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule203 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.HomogeneousSpace X] (h6 : ¬(Subsingleton X)) :
    TopologyByExample.EulerCharacteristicZeroSpace X :=
    CWComplexes.cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_eulerZero
      h6
private theorem clause203 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.HomogeneousSpace X) ∨ (Subsingleton X) ∨
    (TopologyByExample.EulerCharacteristicZeroSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h4 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h5 ↦ Or.inr (@rule203 X ‹TopologicalSpace X› h0 h1 h2 h3 h4
    h5)))) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies203 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause203
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule204 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.HomogeneousSpace X] (h6 : ¬(Subsingleton X)) :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    CWComplexes.cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_admitsGroup
      h6
private theorem clause204 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.HomogeneousSpace X) ∨ (Subsingleton X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h4 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h5 ↦ Or.inr (@rule204 X ‹TopologicalSpace X› h0 h1 h2 h3 h4
    h5)))) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies204 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause204
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule205 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.HomogeneousSpace X] (h6 : ¬(Subsingleton X)) :
    ¬(SimplyConnectedSpace X) :=
    CWComplexes.cw_compact_connected_dimAtMostOne_homogeneous_not_subsingleton_not_simplyConnected
      h6
private theorem clause205 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.HomogeneousSpace X) ∨ (Subsingleton X) ∨ ¬(SimplyConnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h4 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h5 ↦ Or.inr (@rule205 X ‹TopologicalSpace X› h0 h1 h2 h3 h4
    h5)))) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies205 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h)) h)) h)) (clause205
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule206 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X] :
    TopologyByExample.AsphericalSpace X :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_aspherical
private theorem clause206 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    (TopologyByExample.AsphericalSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr (@rule206
    X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies206 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause206 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule207 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X] :
    TopologyByExample.TorsionFreeFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_torsionFreeFundamentalGroup
private theorem clause207 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr (@rule207
    X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies207 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause207 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule208 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X] (h5 :
    ¬(ContractibleSpace X)) (h6 : ¬(Subsingleton X)) :
    ¬(TopologyByExample.FixedPointProperty X) :=
    CWComplexes.cw_compact_connected_dimAtMostOne_not_contractible_not_fixedPointProperty
      h5 h6
private theorem clause208 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    (ContractibleSpace X) ∨ (Subsingleton X) ∨ ¬(TopologyByExample.FixedPointProperty X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (ContractibleSpace X)).elim Or.inl (fun h4 ↦ Or.inr ((Classical.em (Subsingleton
    X)).elim Or.inl (fun h5 ↦ Or.inr (@rule208 X ‹TopologicalSpace X› h0 h1 h2 h3 h4 h5))))))
    Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies208 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h)) h)) h)) (clause208
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule209 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X]
    [TopologyByExample.TrivialFirstHomologySpace X] (h6 : ¬(Subsingleton X)) :
    ContractibleSpace X :=
    TopologyByExample.CWComplexes.cw_compact_connected_dimAtMostOne_trivialH1_contractible h6
private theorem clause209 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    ¬(TopologyByExample.TrivialFirstHomologySpace X) ∨ (Subsingleton X) ∨ (ContractibleSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (CompactSpace X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h3 ↦ Or.inr
    ((Classical.em (TopologyByExample.TrivialFirstHomologySpace X)).elim (fun h4 ↦ Or.inr
    ((Classical.em (Subsingleton X)).elim Or.inl (fun h5 ↦ Or.inr (@rule209 X ‹TopologicalSpace X›
    h0 h1 h2 h3 h4 h5)))) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies209 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨29, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause209
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule210 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] [ContractibleSpace X] :
    TopologyByExample.AdmitsHSpaceStructure X :=
    TopologyByExample.CWComplexes.cw_compact_contractible_admitsHSpaceStructure
private theorem clause210 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ ¬(ContractibleSpace X) ∨ (TopologyByExample.AdmitsHSpaceStructure X)
    :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (ContractibleSpace X)).elim (fun h2 ↦
    Or.inr (@rule210 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies210 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨66,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause210 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule211 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
    TopologyByExample.CWComplexes.cw_compact_dimAtMostOne_finitelyManyOrbits
private theorem clause211 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace
    X)).elim (fun h2 ↦ Or.inr (@rule211 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies211 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨59,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause211 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule212 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] [TopologyByExample.DimAtMostOneSpace X] :
    TopologyByExample.TorsionFreeHomologySpace X :=
    TopologyByExample.CWComplexes.cw_compact_dimAtMostOne_torsionFreeHomology
private theorem clause212 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ ¬(TopologyByExample.DimAtMostOneSpace X) ∨
    (TopologyByExample.TorsionFreeHomologySpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.DimAtMostOneSpace
    X)).elim (fun h2 ↦ Or.inr (@rule212 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies212 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨132,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause212 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule213 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    TopologyByExample.FinitelyGeneratedHomologySpace X :=
    TopologyByExample.CWComplexes.cw_compact_finitelyGeneratedHomology
private theorem clause213 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologyByExample.FinitelyGeneratedHomologySpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule213 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies213 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause213 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule214 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.cw_compact_finitelyGeneratedFundamentalGroup
private theorem clause214 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule214 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies214 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause214 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule215 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    TopologyByExample.FiniteDimensionalSpace X :=
    TopologyByExample.CWComplexes.cw_compact_finiteDimensional
private theorem clause215 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologyByExample.FiniteDimensionalSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule215 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies215 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause215 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule216 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.CWComplexes.cw_compact_locallyCompact
private theorem clause216 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule216 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies216 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause216 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule217 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CWComplexes.cw_compact_metrizable
private theorem clause217 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule217 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies217 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause217 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule218 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [CompactSpace X] :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CWComplexes.cw_compact_separable
private theorem clause218 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule218 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies218 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause218 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule219 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.FiniteDimensionalSpace X] (h4 : ¬(Subsingleton X)) :
    ¬(TopologyByExample.RigidSpace X) :=
    TopologyByExample.CWComplexes.cw_connected_finiteDimensional_not_subsingleton_not_rigid h4
private theorem clause219 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.FiniteDimensionalSpace X) ∨ (Subsingleton X)
    ∨ ¬(TopologyByExample.RigidSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteDimensionalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h3 ↦ Or.inr (@rule219 X ‹TopologicalSpace X› h0 h1 h2 h3))))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies219 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause219 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule220 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.CWComplexes.cw_connected_pathPreconnected
private theorem clause220 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule220 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies220 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause220 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule221 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CWComplexes.cw_connected_locallyCompact_separable
private theorem clause221 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(LocallyCompactSpace X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun
    h2 ↦ Or.inr (@rule221 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies221 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause221 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule222 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] (h4 : ¬(CompactSpace X)) :
    ¬(TopologyByExample.FixedPointProperty X) :=
    TopologyByExample.CWComplexes.cw_connected_locallyCompact_noncompact_not_fixedPointProperty h4
private theorem clause222 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(LocallyCompactSpace X) ∨ (CompactSpace X) ∨
    ¬(TopologyByExample.FixedPointProperty X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun
    h2 ↦ Or.inr ((Classical.em (CompactSpace X)).elim Or.inl (fun h3 ↦ Or.inr (@rule222 X
    ‹TopologicalSpace X› h0 h1 h2 h3)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies222 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause222 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule223 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [TopologyByExample.FiniteDimensionalSpace X] [TopologyByExample.HomogeneousSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.CWComplexes.cw_finiteDimensional_homogeneous_locallyCompact
private theorem clause223 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(TopologyByExample.FiniteDimensionalSpace X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteDimensionalSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule223 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies223 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause223 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule224 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [TopologyByExample.FiniteDimensionalSpace X] [TopologyByExample.HomogeneousSpace X] :
    TopologyByExample.StronglyLocallyHomogeneousSpace X :=
    TopologyByExample.CWComplexes.cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous
private theorem clause224 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(TopologyByExample.FiniteDimensionalSpace X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TopologyByExample.StronglyLocallyHomogeneousSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteDimensionalSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule224 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies224 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨124,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause224 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule225 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    LocallyConnectedSpace X :=
    TopologyByExample.CWComplexes.cw_locallyConnected
private theorem clause225 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ (LocallyConnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr (@rule225 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies225 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause225 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule226 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.CWComplexes.cw_locallyPathConnected
private theorem clause226 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ (LocallyPathConnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr (@rule226 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies226 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause226 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule227 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    T2Space X :=
    TopologyByExample.CWComplexes.cw_t2
private theorem clause227 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ (T2Space X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr (@rule227 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies227 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause227 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule228 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [LocallyCompactSpace X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.CWComplexes.cw_locallyCompact_compactOpenHomeoGroup
private theorem clause228 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(LocallyCompactSpace X) ∨ (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule228 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies228 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause228 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule229 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.AbelianFundamentalGroupSpace X]
    [TopologyByExample.FinitelyGeneratedHomologySpace X] (h5 : ¬(Subsingleton X)) :
    TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.cw_connected_abPi1_fgH_not_subsingleton_fgPi1 h5
private theorem clause229 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.AbelianFundamentalGroupSpace X) ∨
    ¬(TopologyByExample.FinitelyGeneratedHomologySpace X) ∨ (Subsingleton X) ∨
    (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.FinitelyGeneratedHomologySpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h4 ↦ Or.inr (@rule229 X ‹TopologicalSpace X› h0 h1 h2 h3
    h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies229 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨58,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨57, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause229 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule230 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.AbelianFundamentalGroupSpace X]
    [TopologyByExample.TorsionFreeHomologySpace X] (h5 : ¬(Subsingleton X)) :
    TopologyByExample.TorsionFreeFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.cw_connected_abPi1_tfH_not_subsingleton_tfPi1 h5
private theorem clause230 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.AbelianFundamentalGroupSpace X) ∨
    ¬(TopologyByExample.TorsionFreeHomologySpace X) ∨ (Subsingleton X) ∨
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionFreeHomologySpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h4 ↦ Or.inr (@rule230 X ‹TopologicalSpace X› h0 h1 h2 h3
    h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies230 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨132,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨131, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause230 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule231 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.AbelianFundamentalGroupSpace X]
    [TopologyByExample.TrivialFirstHomologySpace X] (h5 : ¬(Subsingleton X)) :
    SimplyConnectedSpace X :=
    cw_connected_abelianFundamentalGroup_trivialFirstHomology_not_subsingleton_simplyConnected
      h5
private theorem clause231 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.AbelianFundamentalGroupSpace X) ∨
    ¬(TopologyByExample.TrivialFirstHomologySpace X) ∨ (Subsingleton X) ∨ (SimplyConnectedSpace X)
    :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.TrivialFirstHomologySpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h4 ↦ Or.inr (@rule231 X ‹TopologicalSpace X› h0 h1 h2 h3
    h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies231 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨137,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause231 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule232 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.FiniteFundamentalGroupSpace X]
    [TopologyByExample.TorsionFreeHomologySpace X] (h5 : ¬(Subsingleton X)) :
    TopologyByExample.TrivialFirstHomologySpace X :=
    cw_connected_finiteFundamentalGroup_torsionFreeHomology_not_subsingleton_trivialFirstHomology
      h5
private theorem clause232 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.FiniteFundamentalGroupSpace X) ∨
    ¬(TopologyByExample.TorsionFreeHomologySpace X) ∨ (Subsingleton X) ∨
    (TopologyByExample.TrivialFirstHomologySpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionFreeHomologySpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h4 ↦ Or.inr (@rule232 X ‹TopologicalSpace X› h0 h1 h2 h3
    h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies232 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨132,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨137, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause232 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule233 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [TopologyByExample.FiniteFundamentalGroupSpace X]
    [TopologyByExample.TorsionFreeFundamentalGroupSpace X] (h5 : ¬(Subsingleton X)) :
    SimplyConnectedSpace X :=
    TopologyByExample.CWComplexes.cw_connected_finite_torsionFree_not_subsingleton_simplyConnected
      h5
private theorem clause233 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.FiniteFundamentalGroupSpace X) ∨
    ¬(TopologyByExample.TorsionFreeFundamentalGroupSpace X) ∨ (Subsingleton X) ∨
    (SimplyConnectedSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (Subsingleton X)).elim Or.inl (fun h4 ↦ Or.inr (@rule233 X ‹TopologicalSpace X› h0 h1 h2 h3
    h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies233 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨131,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause233 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule234 (X : Type u) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X]
    [PreconnectedSpace X] [LocallyCompactSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
    (TopologyByExample.CWComplexes.cw_connected_locallyCompact_polish (X := X)).1
private theorem clause234 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CWComplexSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ ¬(LocallyCompactSpace X) ∨
    (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  (Classical.em (TopologyByExample.CWComplexSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (LocallyCompactSpace X)).elim (fun
    h2 ↦ Or.inr (@rule234 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies234 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨24,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause234 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule235 (X : Type u) [TopologicalSpace X] [TopologyByExample.DSpace X] :
    T0Space X :=
    TopologyByExample.t0Space_of_dSpace
private theorem clause235 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DSpace X) ∨
    (T0Space X) :=
  (Classical.em (TopologyByExample.DSpace X)).elim (fun h0 ↦ Or.inr (@rule235 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies235 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨43, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause235 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule236 (X : Type u) [TopologicalSpace X] [TopologyByExample.DimAtMostOneSpace X] :
    TopologyByExample.FiniteDimensionalSpace X :=
    TopologyByExample.PolishSpaces.dimAtMostOne_finiteDimensional
private theorem clause236 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.DimAtMostOneSpace X) ∨ (TopologyByExample.FiniteDimensionalSpace X) :=
  (Classical.em (TopologyByExample.DimAtMostOneSpace X)).elim (fun h0 ↦ Or.inr (@rule236 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies236 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨44, of_decide_eq_true rfl⟩,
    false), (⟨53, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause236 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule237 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.AbelianHomeomorphismGroup X] :
    Finite X :=
    TopologyByExample.HomeoGroups.discrete_abelianHomeo_finite
private theorem clause237 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.AbelianHomeomorphismGroup X) ∨ (Finite X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule237 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies237 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause237 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule238 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] (h2 : Cardinal.mk X
    = Cardinal.continuum) :
    TopologyByExample.RealcompactSpace X :=
    TopologyByExample.realcompactSpace_of_discreteTopology_of_mk_eq_continuum h2
private theorem clause238 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(Cardinal.mk X = Cardinal.continuum) ∨ (TopologyByExample.RealcompactSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (Cardinal.mk X =
    Cardinal.continuum)).elim (fun h1 ↦ Or.inr (@rule238 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies238 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨16, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause238 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule239 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [CompactSpace X] :
    Finite X :=
    finite_of_compact_of_discrete
private theorem clause239 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(CompactSpace X) ∨ (Finite X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace X)).elim
    (fun h1 ↦ Or.inr (@rule239 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies239 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause239 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule240 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [PreconnectedSpace
    X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_discreteTopology_of_preconnectedSpace
private theorem clause240 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(PreconnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (PreconnectedSpace
    X)).elim (fun h1 ↦ Or.inr (@rule240 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies240 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause240 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule241 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] (h2 : ∀ s : Set X,
    ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) :
    Countable X :=
    TopologyByExample.countable_of_countableExtent h2
private theorem clause241 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨ ¬(∀ s : Set
    X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) ∨ (Countable X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀ s : Set X, ¬
    s.Countable → ∃ x, AccPt x (𝓟 s))).elim (fun h1 ↦ Or.inr (@rule241 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies241 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨35, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause241 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule242 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.CountableHomeomorphismGroup X] :
    Finite X :=
    TopologyByExample.HomeoGroups.discrete_countableHomeo_finite
private theorem clause242 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.CountableHomeomorphismGroup X) ∨ (Finite X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule242 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies242 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause242 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule243 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.HomeomorphismFixedPointProperty X] :
    Subsingleton X :=
    TopologyByExample.HomeoGroups.discrete_hfpp_subsingleton
private theorem clause243 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X) ∨ (Subsingleton X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomeomorphismFixedPointProperty X)).elim (fun h1 ↦ Or.inr (@rule243 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies243 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause243 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule244 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.HomeoGroups.discrete_compactOpenHomeoGroup
private theorem clause244 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule244 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies244 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause244 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule245 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
    TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology
private theorem clause245 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule245 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies245 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨24, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause245 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule246 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    TopologyByExample.PolishSpaces.countableDenseHomogeneous_of_discrete
private theorem clause246 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.CountableDenseHomogeneousSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule246 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies246 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause246 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule247 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    ExtremallyDisconnected X :=
    inferInstance
private theorem clause247 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (ExtremallyDisconnected X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule247 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies247 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨50, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause247 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule248 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.FiniteCantorBendixsonRankSpace X :=
    TopologyByExample.finiteCantorBendixsonRankSpace_of_discreteTopology
private theorem clause248 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.FiniteCantorBendixsonRankSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule248 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies248 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨52, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause248 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule249 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.FullyT4Space X :=
    inferInstance
private theorem clause249 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.FullyT4Space X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule249 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies249 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause249 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
