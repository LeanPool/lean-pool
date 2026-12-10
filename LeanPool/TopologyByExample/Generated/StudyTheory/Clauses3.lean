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

private theorem rule250 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.discrete_linearlyOrderable
private theorem clause250 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨ (∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule250 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies250 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause250 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule251 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
    inferInstance
private theorem clause251 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.LocallyArcConnectedSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule251 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies251 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause251 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule252 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    LocallyConnectedSpace X :=
    inferInstance
private theorem clause252 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (LocallyConnectedSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule252 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies252 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause252 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule253 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.MetrizableSpace X :=
    inferInstance
private theorem clause253 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule253 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies253 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause253 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule254 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.PSpace X :=
    TopologyByExample.DiscreteTopology.pSpace
private theorem clause254 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.PSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule254 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies254 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨96, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause254 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule255 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.ScatteredSpace X :=
    inferInstance
private theorem clause255 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule255 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies255 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause255 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule256 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.SigmaLocallyFiniteBase X :=
    inferInstance
private theorem clause256 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.SigmaLocallyFiniteBase X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule256 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies256 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause256 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule257 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.StronglyLocallyHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.discrete_slh
private theorem clause257 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.StronglyLocallyHomogeneousSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule257 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies257 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨124, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause257 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule258 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.StronglyTwoHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.discrete_stronglyTwoHomogeneous
private theorem clause258 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.StronglyTwoHomogeneousSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule258 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies258 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨122, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause258 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule259 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    WeaklyLocallyCompactSpace X :=
    inferInstance
private theorem clause259 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (WeaklyLocallyCompactSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule259 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies259 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause259 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule260 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    ZeroDimensionalSpace X :=
    inferInstance
private theorem clause260 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (ZeroDimensionalSpace X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule260 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies260 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause260 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule261 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [IndiscreteTopology
    X] :
    Subsingleton X :=
    subsingleton_iff_discrete_and_indiscrete.2 ⟨inferInstance, inferInstance⟩
private theorem clause261 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(IndiscreteTopology X) ∨ (Subsingleton X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (IndiscreteTopology
    X)).elim (fun h1 ↦ Or.inr (@rule261 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies261 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨79, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause261 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule262 (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.discrete_nonempty_admitsTopologicalGroupStructure
private theorem clause262 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ ¬(Nonempty X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim Or.inl (fun h1 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1 (@rule262 X ‹TopologicalSpace X› h0
    h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies262 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause262
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule263 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.TorsionHomeomorphismGroup X] :
    Finite X :=
    TopologyByExample.HomeoGroups.discrete_torsionHomeo_finite
private theorem clause263 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.TorsionHomeomorphismGroup X) ∨ (Finite X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule263 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies263 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨133, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause263 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule264 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.UniquelyHomogeneousSpace X] :
    TopologyByExample.AbelianHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.discrete_uniquelyHomogeneous_abelian
private theorem clause264 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨ (TopologyByExample.AbelianHomeomorphismGroup
    X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h1 ↦ Or.inr (@rule264 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies264 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause264 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule265 (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [TopologyByExample.UniquelyHomogeneousSpace X] :
    Finite X :=
    TopologyByExample.HomeoGroups.discrete_uniquelyHomogeneous_finite
private theorem clause265 (X : Type u) [TopologicalSpace X] : ¬(DiscreteTopology X) ∨
    ¬(TopologyByExample.UniquelyHomogeneousSpace X) ∨ (Finite X) :=
  (Classical.em (DiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.UniquelyHomogeneousSpace X)).elim (fun h1 ↦ Or.inr (@rule265 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies265 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause265 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule266 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.BiconnectedSpace X :=
    inferInstance
private theorem clause266 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ (TopologyByExample.BiconnectedSpace X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr (@rule266 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies266 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause266 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule267 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.HasCountableDispersionSet X :=
    inferInstance
private theorem clause267 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr (@rule267 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies267 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause267 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule268 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X]
    [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_hasDispersionPoint_locallyConnected
private theorem clause268 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule268 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies268 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause268 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule269 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X]
    [LocallyConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.pathConnectedSpace_of_hasDispersionPoint_locallyConnected
private theorem clause269 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨
    (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule269 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies269 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause269 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule270 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X]
    [LocallyConnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_hasDispersionPoint_locallyConnected
private theorem clause270 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(LocallyConnectedSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule270 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies270 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause270 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule271 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X]
    (h2 : ¬(T0Space X)) :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_hasDispersionPoint_not_t0 h2
private theorem clause271 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ (T0Space X) ∨ (IndiscreteTopology X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T0Space X)).elim Or.inl (fun h1 ↦ Or.inr (@rule271 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies271 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨79, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause271 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule272 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [CompletelyNormalSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_completelyNormal_metrizable
private theorem clause272 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(CompletelyNormalSpace X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyNormalSpace X)).elim (fun h1 ↦ Or.inr (@rule272 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies272 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause272 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule273 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [TopologyByExample.CountablyTightSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_countableTightness_metrizable
private theorem clause273 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(TopologyByExample.CountablyTightSpace X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyTightSpace X)).elim (fun h1 ↦ Or.inr (@rule273 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies273 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause273 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule274 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [FirstCountableTopology X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_firstCountable_metrizable
private theorem clause274 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(FirstCountableTopology X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (FirstCountableTopology X)).elim (fun h1 ↦ Or.inr (@rule274 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies274 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause274 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule275 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
    TopologyByExample.CompactHausdorff.dyadic_ccc
private theorem clause275 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr (@rule275 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies275 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause275 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule276 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] :
    CompactSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_compact
private theorem clause276 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr (@rule276 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies276 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause276 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule277 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] :
    T2Space X :=
    TopologyByExample.CompactHausdorff.dyadic_t2
private theorem clause277 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    (T2Space X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr (@rule277 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies277 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause277 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule278 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] (h2 :
    ¬(Finite X)) :
    TopologyByExample.HasNontrivialConvergentSequence X :=
    TopologyByExample.CompactHausdorff.dyadic_infinite_hasNontrivialConvergentSequence h2
private theorem clause278 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    (Finite X) ∨ (TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Finite
    X)).elim Or.inl (fun h1 ↦ Or.inr (@rule278 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies278 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨71, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause278 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule279 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] (h2 :
    ¬(TopologyByExample.WeightAtMostContinuum X)) :
    TopologyByExample.ContainsBetaNat X :=
    TopologyByExample.CompactHausdorff.dyadic_not_weightAtMostContinuum_containsBetaNat h2
private theorem clause279 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    (TopologyByExample.WeightAtMostContinuum X) ∨ (TopologyByExample.ContainsBetaNat X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WeightAtMostContinuum X)).elim Or.inl (fun h1 ↦ Or.inr (@rule279 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies279 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, true), (⟨28, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause279 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule280 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [TopologyByExample.RadialSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_radial_metrizable
private theorem clause280 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(TopologyByExample.RadialSpace X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.RadialSpace X)).elim (fun h1 ↦ Or.inr (@rule280 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies280 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause280 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule281 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [TopologyByExample.ScatteredSpace X] :
    Countable X :=
    TopologyByExample.CompactHausdorff.dyadic_scattered_countable
private theorem clause281 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (Countable X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule281 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies281 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause281 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule282 (X : Type u) [TopologicalSpace X] [TopologyByExample.DyadicSpace X]
    [TopologyByExample.WeightAtMostContinuum X] :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CompactHausdorff.dyadic_weightAtMostContinuum_separable
private theorem clause282 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.DyadicSpace X) ∨
    ¬(TopologyByExample.WeightAtMostContinuum X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.DyadicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WeightAtMostContinuum X)).elim (fun h1 ↦ Or.inr (@rule282 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies282 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause282 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule283 (X : Type u) [TopologicalSpace X] [TopologyByExample.EberleinCompactSpace
    X] (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable) :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.CompactHausdorff.eberleinCompact_ccc_metrizable h2
private theorem clause283 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EberleinCompactSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologyByExample.EberleinCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀
    S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim
    (fun h1 ↦ Or.inr (@rule283 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies283 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨47, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause283 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule284 (X : Type u) [TopologicalSpace X] [TopologyByExample.EberleinCompactSpace
    X] :
    TopologyByExample.CorsonCompactSpace X :=
    TopologyByExample.CompactHausdorff.eberleinCompact_corsonCompact
private theorem clause284 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EberleinCompactSpace X) ∨ (TopologyByExample.CorsonCompactSpace X) :=
  (Classical.em (TopologyByExample.EberleinCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule284 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies284 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨47, of_decide_eq_true rfl⟩,
    false), (⟨31, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause284 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule285 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_countableDenseHomogeneous
      h3
private theorem clause285 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ (TopologyByExample.CountableDenseHomogeneousSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule285 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies285 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨33,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause285 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule286 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    PolishSpaces.admitsTopologicalGroupStructure_of_embeddableInRealLine_homogeneous
      h3
private theorem clause286 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ (TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule286 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies286 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨3,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause286 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule287 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_linearlyOrderable
      h3
private theorem clause287 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule287 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies287 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨83,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause287 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule288 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    LocallyCompactSpace X :=
    PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyCompact
      h3
private theorem clause288 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule288 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies288 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨85,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause288 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule289 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    LocallyConnectedSpace X :=
    PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_locallyConnected
      h3
private theorem clause289 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ (LocallyConnectedSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule289 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies289 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨86,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause289 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule290 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    ¬(CompactSpace X) :=
    PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_not_compact
      h3
private theorem clause290 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    (TotallyDisconnectedSpace X) ∨ ¬(CompactSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomogeneousSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule290 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies290 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨22,
    of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_false (P := proposition X)) h)) h)) (clause290 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule291 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] :
    TopologyByExample.CountableDimensionalSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_countableDimensional
private theorem clause291 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (TopologyByExample.CountableDimensionalSpace X)
    :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr (@rule291 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies291 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨34, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause291 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule292 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] :
    TopologyByExample.DimAtMostOneSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_dimAtMostOne
private theorem clause292 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (TopologyByExample.DimAtMostOneSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr (@rule292 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies292 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨44, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause292 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule293 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] :
    TopologyByExample.HasCountableDispersionSet X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_hasCountableDispersionSet
private theorem clause293 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (TopologyByExample.HasCountableDispersionSet X)
    :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr (@rule293 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies293 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause293 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule294 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] :
    SecondCountableTopology X :=
    TopologyByExample.embeddableInRealLine_secondCountable
private theorem clause294 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (SecondCountableTopology X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr (@rule294 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies294 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause294 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule295 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] (h2 : ¬(TopologyByExample.PunctiformSpace X)) :
    ¬(TopologyByExample.RigidSpace X) :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_not_punctiform_not_rigid h2
private theorem clause295 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (TopologyByExample.PunctiformSpace X) ∨
    ¬(TopologyByExample.RigidSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PunctiformSpace X)).elim Or.inl (fun h1 ↦ Or.inr (@rule295 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies295 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause295
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule296 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
private theorem clause296 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X)
    ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule296 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies296 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause296 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule297 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.PunctiformSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_punctiform_zeroDimensional
private theorem clause297 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.PunctiformSpace X) ∨
    (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PunctiformSpace X)).elim (fun h1 ↦ Or.inr (@rule297 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies297 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause297 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule298 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.TotallyPathDisconnectedSpace X] :
    TotallyDisconnectedSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_totallyPathDisconnected_totallyDisconnected
private theorem clause298 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.TotallyPathDisconnectedSpace
    X) ∨ (TotallyDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule298 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies298 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause298 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule299 (X : Type u) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine
    X] [TopologyByExample.TotallyPathDisconnectedSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.PolishSpaces.embeddableInRealLine_totallyPathDisconnected_zeroDimensional
private theorem clause299 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ ¬(TopologyByExample.TotallyPathDisconnectedSpace
    X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule299 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies299 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause299 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule300 (X : Type u) [TopologicalSpace X] [ExtremallyDisconnected X]
    [PreconnectedSpace X] :
    PreirreducibleSpace X :=
    TopologyByExample.preirreducibleSpace_of_extremallyDisconnected_of_preconnectedSpace
private theorem clause300 (X : Type u) [TopologicalSpace X] : ¬(ExtremallyDisconnected X) ∨
    ¬(PreconnectedSpace X) ∨ (PreirreducibleSpace X) :=
  (Classical.em (ExtremallyDisconnected X)).elim (fun h0 ↦ Or.inr ((Classical.em (PreconnectedSpace
    X)).elim (fun h1 ↦ Or.inr (@rule300 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies300 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause300 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule301 (X : Type u) [TopologicalSpace X] [ExtremallyDisconnected X] :
    TopologyByExample.FSpace X :=
    TopologyByExample.CompactHausdorff.extremallyDisconnected_fSpace
private theorem clause301 (X : Type u) [TopologicalSpace X] : ¬(ExtremallyDisconnected X) ∨
    (TopologyByExample.FSpace X) :=
  (Classical.em (ExtremallyDisconnected X)).elim (fun h0 ↦ Or.inr (@rule301 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies301 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    false), (⟨51, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause301 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule302 (X : Type u) [TopologicalSpace X] [ExtremallyDisconnected X]
    [TopologyByExample.SemiregularSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_extremallyDisconnected_of_semiregularSpace
private theorem clause302 (X : Type u) [TopologicalSpace X] : ¬(ExtremallyDisconnected X) ∨
    ¬(TopologyByExample.SemiregularSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (ExtremallyDisconnected X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SemiregularSpace X)).elim (fun h1 ↦ Or.inr (@rule302 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies302 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    false), (⟨112, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause302 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule303 (X : Type u) [TopologicalSpace X] [ExtremallyDisconnected X] [T2Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
    TopologyByExample.SequentiallyDiscreteSpace.of_extremallyDisconnected
private theorem clause303 (X : Type u) [TopologicalSpace X] : ¬(ExtremallyDisconnected X) ∨
    ¬(T2Space X) ∨ (TopologyByExample.SequentiallyDiscreteSpace X) :=
  (Classical.em (ExtremallyDisconnected X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim
    (fun h1 ↦ Or.inr (@rule303 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies303 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause303 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule304 (X : Type u) [TopologicalSpace X] [ExtremallyDisconnected X] [T2Space X] :
    TotallySeparatedSpace X :=
    TopologyByExample.ExtremallyDisconnected.totallySeparatedSpace
private theorem clause304 (X : Type u) [TopologicalSpace X] : ¬(ExtremallyDisconnected X) ∨
    ¬(T2Space X) ∨ (TotallySeparatedSpace X) :=
  (Classical.em (ExtremallyDisconnected X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim
    (fun h1 ↦ Or.inr (@rule304 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies304 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause304 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule305 (X : Type u) [TopologicalSpace X] [TopologyByExample.FSpace X]
    [CompactSpace X] [T2Space X] (h4 : ¬(Finite X)) :
    TopologyByExample.ContainsBetaNat X :=
    TopologyByExample.CompactHausdorff.fSpace_compact_t2_infinite_containsBetaNat h4
private theorem clause305 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FSpace X) ∨
    ¬(CompactSpace X) ∨ ¬(T2Space X) ∨ (Finite X) ∨ (TopologyByExample.ContainsBetaNat X) :=
  (Classical.em (TopologyByExample.FSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (Finite X)).elim Or.inl (fun h3 ↦ Or.inr (@rule305 X ‹TopologicalSpace X› h0 h1 h2 h3))))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies305 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨51, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true), (⟨28, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause305 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule306 (X : Type u) [TopologicalSpace X] [TopologyByExample.FSpace X]
    [CompletelyRegularSpace X] [T2Space X] :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
    CompactHausdorff.fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence
private theorem clause306 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FSpace X) ∨
    ¬(CompletelyRegularSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (TopologyByExample.FSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyRegularSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦
    Or.inr (@rule306 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies306 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨51, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨71,
    of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_false (P := proposition X)) h)) h)) (clause306 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule307 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteCantorBendixsonRankSpace X] :
    TopologyByExample.ScatteredSpace X :=
    TopologyByExample.scatteredSpace_of_finiteCantorBendixsonRankSpace
private theorem clause307 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteCantorBendixsonRankSpace X) ∨ (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (TopologyByExample.FiniteCantorBendixsonRankSpace X)).elim (fun h0 ↦ Or.inr
    (@rule307 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies307 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨52, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause307 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule308 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteDimensionalSpace X] [SecondCountableTopology X] [RegularSpace X] :
    TopologyByExample.CountableDimensionalSpace X :=
    TopologyByExample.PolishSpaces.finiteDimensional_secondCountable_regular_countableDimensional
private theorem clause308 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(RegularSpace
    X) ∨ (TopologyByExample.CountableDimensionalSpace X) :=
  (Classical.em (TopologyByExample.FiniteDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (RegularSpace X)).elim (fun
    h2 ↦ Or.inr (@rule308 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies308 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨53, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨34,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause308 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule309 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteFundamentalGroupSpace X] :
    TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.finiteFundamentalGroup_finitelyGeneratedFundamentalGroup
private theorem clause309 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteFundamentalGroupSpace X) ∨
    (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.FiniteFundamentalGroupSpace X)).elim (fun h0 ↦ Or.inr (@rule309
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies309 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨54, of_decide_eq_true rfl⟩,
    false), (⟨57, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause309 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule310 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] [TopologyByExample.FinitelyManyOrbitsSpace X] :
    Finite X :=
    TopologyByExample.HomeoGroups.finiteHomeo_finitelyManyOrbits_finite
private theorem clause310 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨ ¬(TopologyByExample.FinitelyManyOrbitsSpace
    X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.FinitelyManyOrbitsSpace X)).elim (fun h1 ↦ Or.inr (@rule310 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies310 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨55, of_decide_eq_true rfl⟩,
    false), (⟨59, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause310 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule311 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] :
    TopologyByExample.CountableHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.finiteHomeomorphismGroup_countableHomeomorphismGroup
private theorem clause311 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨
    (TopologyByExample.CountableHomeomorphismGroup X) :=
  (Classical.em (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h0 ↦ Or.inr (@rule311 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies311 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨55, of_decide_eq_true rfl⟩,
    false), (⟨36, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause311 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule312 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] :
    TopologyByExample.TorsionHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.finiteHomeomorphismGroup_torsionHomeomorphismGroup
private theorem clause312 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨ (TopologyByExample.TorsionHomeomorphismGroup
    X) :=
  (Classical.em (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h0 ↦ Or.inr (@rule312 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies312 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨55, of_decide_eq_true rfl⟩,
    false), (⟨133, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause312 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule313 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] [T1Space X] [TopologyByExample.OpenOrbitsSpace
    X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.finiteHomeo_t1_openOrbits_discrete
private theorem clause313 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨ ¬(T1Space X) ∨
    ¬(TopologyByExample.OpenOrbitsSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.OpenOrbitsSpace X)).elim (fun h2 ↦ Or.inr (@rule313 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies313 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨55, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause313 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule314 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.finiteHomeomorphismGroup_compactOpenHomeoGroup
private theorem clause314 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨ (TopologyByExample.CompactOpenHomeoGroup X)
    :=
  (Classical.em (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h0 ↦ Or.inr (@rule314 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies314 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨55, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause314 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule315 (X : Type u) [TopologicalSpace X] [Finite X] :
    AlexandrovDiscrete X :=
    Finite.toAlexandrovDiscrete
private theorem clause315 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ (AlexandrovDiscrete X)
    :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule315 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies315 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨4, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause315 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule316 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.finite_compactOpenHomeoGroup
private theorem clause316 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule316 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies316 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause316 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule317 (X : Type u) [TopologicalSpace X] [Finite X] :
    CompactSpace X :=
    Finite.compactSpace
private theorem clause317 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ (CompactSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule317 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies317 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause317 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule318 (X : Type u) [TopologicalSpace X] [Finite X] :
    Countable X :=
    inferInstance
private theorem clause318 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ (Countable X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule318 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies318 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause318 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule319 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.FSpace X :=
    TopologyByExample.finite_fSpace
private theorem clause319 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.FSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule319 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies319 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨51, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause319 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule320 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.FiniteHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.finite_finiteHomeomorphismGroup
private theorem clause320 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.FiniteHomeomorphismGroup X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule320 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies320 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨55, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause320 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule321 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
    TopologyByExample.HomeoGroups.finite_finitelyManyOrbits
private theorem clause321 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule321 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies321 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨59, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause321 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule322 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
    TopologyByExample.finite_hereditarilyParacompactSpace
private theorem clause322 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.HereditarilyParacompactSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule322 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies322 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨74, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause322 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule323 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologicalSpace.NoetherianSpace X :=
    inferInstance
private theorem clause323 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologicalSpace.NoetherianSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule323 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies323 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨91, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause323 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule324 (X : Type u) [TopologicalSpace X] [Finite X] :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
    TopologyByExample.CompactHausdorff.finite_not_hasNontrivialConvergentSequence
private theorem clause324 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule324 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies324 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨71, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause324 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule325 (X : Type u) [TopologicalSpace X] [Finite X] :
    TopologyByExample.ScottTopologySpace X :=
    TopologyByExample.finite_scottTopologySpace
private theorem clause325 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (TopologyByExample.ScottTopologySpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule325 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies325 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨109, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause325 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule326 (X : Type u) [TopologicalSpace X] [Finite X] :
    SecondCountableTopology X :=
    inferInstance
private theorem clause326 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨
    (SecondCountableTopology X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr (@rule326 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies326 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause326 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule327 (X : Type u) [TopologicalSpace X] [Finite X] [T0Space X]
    [TopologyByExample.HomogeneousSpace X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.finite_t0_homogeneous_discrete
private theorem clause327 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T0Space X) ∨
    ¬(TopologyByExample.HomogeneousSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule327 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies327 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause327 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule328 (X : Type u) [TopologicalSpace X] [Finite X] [T0Space X] :
    TopologyByExample.FiniteCantorBendixsonRankSpace X :=
    TopologyByExample.finiteCantorBendixsonRankSpace_of_finite_of_t0Space
private theorem clause328 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T0Space X) ∨
    (TopologyByExample.FiniteCantorBendixsonRankSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦ Or.inr
    (@rule328 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies328 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause328 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule329 (X : Type u) [TopologicalSpace X] [Finite X] [T0Space X] :
    TopologyByExample.ScatteredSpace X :=
    inferInstance
private theorem clause329 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T0Space X) ∨
    (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦ Or.inr
    (@rule329 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies329 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause329 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule330 (X : Type u) [TopologicalSpace X] [Finite X] [T0Space X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.soberSpace_of_finite_of_t0Space
private theorem clause330 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T0Space X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦ Or.inr
    (@rule330 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies330 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause330 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule331 (X : Type u) [TopologicalSpace X] [Finite X] [T1Space X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.CompactHausdorff.finite_t1_linearlyOrderable
private theorem clause331 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T1Space X) ∨ (∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h1 ↦ Or.inr
    (@rule331 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies331 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause331 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule332 (X : Type u) [TopologicalSpace X] [Finite X] [T2Space X] :
    TopologyByExample.DyadicSpace X :=
    TopologyByExample.CompactHausdorff.finite_t2_dyadic
private theorem clause332 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T2Space X) ∨
    (TopologyByExample.DyadicSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦ Or.inr
    (@rule332 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies332 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause332 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule333 (X : Type u) [TopologicalSpace X] [Finite X] [T2Space X] :
    TopologyByExample.EberleinCompactSpace X :=
    TopologyByExample.CompactHausdorff.finite_t2_eberleinCompact
private theorem clause333 (X : Type u) [TopologicalSpace X] : ¬(Finite X) ∨ ¬(T2Space X) ∨
    (TopologyByExample.EberleinCompactSpace X) :=
  (Classical.em (Finite X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦ Or.inr
    (@rule333 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies333 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause333 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule334 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FinitelyManyOrbitsSpace X] [TopologyByExample.RigidSpace X] :
    Finite X :=
    TopologyByExample.HomeoGroups.finitelyManyOrbits_rigid_finite
private theorem clause334 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FinitelyManyOrbitsSpace X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (Finite X)
    :=
  (Classical.em (TopologyByExample.FinitelyManyOrbitsSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.RigidSpace X)).elim (fun h1 ↦ Or.inr (@rule334 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies334 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨59, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause334 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule335 (X : Type u) [TopologicalSpace X] [FirstCountableTopology X] :
    FrechetUrysohnSpace X :=
    inferInstance
private theorem clause335 (X : Type u) [TopologicalSpace X] : ¬(FirstCountableTopology X) ∨
    (FrechetUrysohnSpace X) :=
  (Classical.em (FirstCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule335 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies335 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    false), (⟨62, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause335 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule336 (X : Type u) [TopologicalSpace X] [FirstCountableTopology X] [T0Space X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.firstCountable_t0_admitsGroup_metrizable
private theorem clause336 (X : Type u) [TopologicalSpace X] : ¬(FirstCountableTopology X) ∨
    ¬(T0Space X) ∨ ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨
    (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (FirstCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim
    (fun h2 ↦ Or.inr (@rule336 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies336 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause336 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule337 (X : Type u) [TopologicalSpace X] [FirstCountableTopology X] [T2Space X]
    [CountablyCompactSpace X] :
    RegularSpace X :=
    TopologyByExample.regularSpace_of_firstCountableTopology_of_countablyCompactSpace
private theorem clause337 (X : Type u) [TopologicalSpace X] : ¬(FirstCountableTopology X) ∨
    ¬(T2Space X) ∨ ¬(CountablyCompactSpace X) ∨ (RegularSpace X) :=
  (Classical.em (FirstCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (CountablyCompactSpace X)).elim (fun h2 ↦ Or.inr (@rule337 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies337 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause337 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule338 (X : Type u) [TopologicalSpace X] [FirstCountableTopology X]
    [TopologyByExample.UniqueSequentialLimitsSpace X] :
    T2Space X :=
    TopologyByExample.t2Space_of_firstCountableTopology_of_uniqueSequentialLimitsSpace
private theorem clause338 (X : Type u) [TopologicalSpace X] : ¬(FirstCountableTopology X) ∨
    ¬(TopologyByExample.UniqueSequentialLimitsSpace X) ∨ (T2Space X) :=
  (Classical.em (FirstCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.UniqueSequentialLimitsSpace X)).elim (fun h1 ↦ Or.inr (@rule338 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies338 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause338 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule339 (X : Type u) [TopologicalSpace X] [T0Space X] [FirstCountableTopology X]
    [TopologyByExample.WellFilteredSpace X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.OpenProblemTheorems.soberSpace_of_firstCountable_of_wellFiltered
private theorem clause339 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(FirstCountableTopology X) ∨ ¬(TopologyByExample.WellFilteredSpace X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (FirstCountableTopology X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.WellFilteredSpace X)).elim (fun h2 ↦ Or.inr
    (@rule339 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies339 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨121,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause339 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule340 (X : Type u) [TopologicalSpace X] [TopologyByExample.FixedPointProperty X]
    [TopologyByExample.EmbeddableInRealLine X] :
    CompactSpace X :=
    TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact
private theorem clause340 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FixedPointProperty X) ∨ ¬(TopologyByExample.EmbeddableInRealLine X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.FixedPointProperty X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule340 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies340 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨61, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause340 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule341 (X : Type u) [TopologicalSpace X] [TopologyByExample.FixedPointProperty X] :
    PreconnectedSpace X :=
    TopologyByExample.PolishSpaces.fixedPointProperty_preconnected
private theorem clause341 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FixedPointProperty X) ∨ (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.FixedPointProperty X)).elim (fun h0 ↦ Or.inr (@rule341 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies341 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨61, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause341 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule342 (X : Type u) [TopologicalSpace X] [TopologyByExample.FixedPointProperty X] :
    TopologyByExample.HomeomorphismFixedPointProperty X :=
    TopologyByExample.HomeoGroups.fixedPointProperty_hfpp
private theorem clause342 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FixedPointProperty X) ∨ (TopologyByExample.HomeomorphismFixedPointProperty
    X) :=
  (Classical.em (TopologyByExample.FixedPointProperty X)).elim (fun h0 ↦ Or.inr (@rule342 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies342 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨61, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause342 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule343 (X : Type u) [TopologicalSpace X] [FrechetUrysohnSpace X] :
    TopologyByExample.RadialSpace X :=
    TopologyByExample.CompactHausdorff.frechetUrysohn_radial
private theorem clause343 (X : Type u) [TopologicalSpace X] : ¬(FrechetUrysohnSpace X) ∨
    (TopologyByExample.RadialSpace X) :=
  (Classical.em (FrechetUrysohnSpace X)).elim (fun h0 ↦ Or.inr (@rule343 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies343 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨62, of_decide_eq_true rfl⟩,
    false), (⟨103, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause343 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule344 (X : Type u) [TopologicalSpace X] [FrechetUrysohnSpace X] :
    SequentialSpace X :=
    inferInstance
private theorem clause344 (X : Type u) [TopologicalSpace X] : ¬(FrechetUrysohnSpace X) ∨
    (SequentialSpace X) :=
  (Classical.em (FrechetUrysohnSpace X)).elim (fun h0 ↦ Or.inr (@rule344 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies344 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨62, of_decide_eq_true rfl⟩,
    false), (⟨114, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause344 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule345 (X : Type u) [TopologicalSpace X] (h1 : TopologyByExample.FullyT4Space X ∧
    T1Space X) :
    TopologyByExample.FullyT4Space X :=
    TopologyByExample.fullyT4Space_of_fullyNormalSpace h1
private theorem clause345 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FullyT4Space X ∧
    T1Space X) ∨ (TopologyByExample.FullyT4Space X) :=
  (Classical.em (TopologyByExample.FullyT4Space X ∧ T1Space X)).elim (fun h0 ↦ Or.inr (@rule345 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies345 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨63, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause345 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule346 (X : Type u) [TopologicalSpace X] (h1 : TopologyByExample.FullyT4Space X ∧
    T1Space X) :
    T1Space X :=
    TopologyByExample.t1Space_of_fullyNormalSpace h1
private theorem clause346 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FullyT4Space X ∧
    T1Space X) ∨ (T1Space X) :=
  (Classical.em (TopologyByExample.FullyT4Space X ∧ T1Space X)).elim (fun h0 ↦ Or.inr (@rule346 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies346 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨63, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause346 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule347 (X : Type u) [TopologicalSpace X] [TopologyByExample.FullyT4Space X] :
    TopologyByExample.CountablyParacompactSpace X :=
    TopologyByExample.FullyT4Space.countablyParacompactSpace
private theorem clause347 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FullyT4Space X)
    ∨ (TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (TopologyByExample.FullyT4Space X)).elim (fun h0 ↦ Or.inr (@rule347 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies347 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨64, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause347 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule348 (X : Type u) [TopologicalSpace X] [TopologyByExample.FullyT4Space X] :
    NormalSpace X :=
    inferInstance
private theorem clause348 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FullyT4Space X)
    ∨ (NormalSpace X) :=
  (Classical.em (TopologyByExample.FullyT4Space X)).elim (fun h0 ↦ Or.inr (@rule348 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies348 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨64, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause348 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule349 (X : Type u) [TopologicalSpace X] [TopologyByExample.FullyT4Space X]
    [T1Space X] :
    TopologyByExample.FullyT4Space X ∧ T1Space X :=
    TopologyByExample.fullyNormalSpace_of_fullyT4Space_of_t1Space
private theorem clause349 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.FullyT4Space X)
    ∨ ¬(T1Space X) ∨ (TopologyByExample.FullyT4Space X ∧ T1Space X) :=
  (Classical.em (TopologyByExample.FullyT4Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr (@rule349 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies349 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨64, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨63, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause349 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule350 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.FunctionallyHausdorffSpace X] :
    T25Space X :=
    inferInstance
private theorem clause350 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.FunctionallyHausdorffSpace X) ∨ (T25Space X) :=
  (Classical.em (TopologyByExample.FunctionallyHausdorffSpace X)).elim (fun h0 ↦ Or.inr (@rule350 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies350 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨65, of_decide_eq_true rfl⟩,
    false), (⟨141, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause350 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule351 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.HasCountableDispersionSet X :=
    TopologyByExample.PolishSpaces.hasDispersionPoint_hasCountableDispersionSet
private theorem clause351 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HasDispersionPoint X) ∨ (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (TopologyByExample.HasDispersionPoint X)).elim (fun h0 ↦ Or.inr (@rule351 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies351 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨69, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause351 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule352 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasIsolatedPoint X] :
    ¬(TopologyByExample.NowhereLocallyCompactSpace X) :=
    TopologyByExample.PolishSpaces.hasIsolatedPoint_not_nowhereLocallyCompact
private theorem clause352 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HasIsolatedPoint
    X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h0 ↦ Or.inr (@rule352 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies352 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨70, of_decide_eq_true rfl⟩,
    false), (⟨93, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause352 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule353 (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace
    X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
    TopologyByExample.locallyArcConnectedSpace_of_t2_locallyPathConnected
private theorem clause353 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(LocallyPathConnectedSpace X) ∨ (TopologyByExample.LocallyArcConnectedSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyPathConnectedSpace
    X)).elim (fun h1 ↦ Or.inr (@rule353 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies353 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause353 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule354 (X : Type u) [TopologicalSpace X] [T2Space X]
    [TopologyByExample.PathPreconnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_t2_pathPreconnected
private theorem clause354 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PathPreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule354 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies354 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause354 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule355 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] [TopologyByExample.BiconnectedSpace X] :
    Finite X :=
    TopologyByExample.finite_of_hereditarilyConnected_biconnected
private theorem clause355 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨
    (Finite X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule355 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies355 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause355 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule356 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] [TopologyByExample.FullyT4Space X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_hereditarilyConnectedSpace_of_fullyT4Space
private theorem clause356 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ ¬(TopologyByExample.FullyT4Space X) ∨
    (CompactSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.FullyT4Space X)).elim (fun h1 ↦ Or.inr (@rule356 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies356 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause356 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule357 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] :
    CompletelyNormalSpace X :=
    TopologyByExample.HereditarilyConnectedSpace.completelyNormalSpace
private theorem clause357 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule357 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies357 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause357 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule358 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] :
    PreirreducibleSpace X :=
    TopologyByExample.HereditarilyConnectedSpace.preirreducibleSpace
private theorem clause358 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ (PreirreducibleSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule358 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies358 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause358 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule359 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.HereditarilyConnectedSpace.locallyPathConnectedSpace
private theorem clause359 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ (LocallyPathConnectedSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule359 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies359 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause359 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule360 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyConnectedSpace X] :
    TopologyByExample.UltraconnectedSpace X :=
    TopologyByExample.HereditarilyConnectedSpace.ultraconnectedSpace
private theorem clause360 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyConnectedSpace X) ∨ (TopologyByExample.UltraconnectedSpace X)
    :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule360 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies360 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨138, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause360 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule361 (X : Type u) [TopologicalSpace X] [HereditarilyLindelofSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
    TopologyByExample.countableChainCondition_of_hereditarilyLindelofSpace
private theorem clause361 (X : Type u) [TopologicalSpace X] : ¬(HereditarilyLindelofSpace X) ∨ (∀
    S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  (Classical.em (HereditarilyLindelofSpace X)).elim (fun h0 ↦ Or.inr (@rule361 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies361 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨73, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause361 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule362 (X : Type u) [TopologicalSpace X] [HereditarilyLindelofSpace X] :
    LindelofSpace X :=
    inferInstance
private theorem clause362 (X : Type u) [TopologicalSpace X] : ¬(HereditarilyLindelofSpace X) ∨
    (LindelofSpace X) :=
  (Classical.em (HereditarilyLindelofSpace X)).elim (fun h0 ↦ Or.inr (@rule362 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies362 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨73, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause362 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule363 (X : Type u) [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [RegularSpace X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilyLindelof_regular_hereditarilyParacompact
private theorem clause363 (X : Type u) [TopologicalSpace X] : ¬(HereditarilyLindelofSpace X) ∨
    ¬(RegularSpace X) ∨ (TopologyByExample.HereditarilyParacompactSpace X) :=
  (Classical.em (HereditarilyLindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace
    X)).elim (fun h1 ↦ Or.inr (@rule363 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies363 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨73, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause363 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule364 (X : Type u) [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [TopologyByExample.ScatteredSpace X] :
    Countable X :=
    TopologyByExample.ScatteredSpace.countable
private theorem clause364 (X : Type u) [TopologicalSpace X] : ¬(HereditarilyLindelofSpace X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (Countable X) :=
  (Classical.em (HereditarilyLindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule364 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies364 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨73, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause364 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule365 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyParacompactSpace X] (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s
    ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) [NormalSpace X] [T1Space X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilyParacompact_ccc_normal_t1_perfectlyNormal h2
private theorem clause365 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ ¬(NormalSpace X) ∨ ¬(T1Space X) ∨
    (PerfectlyNormalSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h1 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h3 ↦ Or.inr (@rule365 X ‹TopologicalSpace X› h0 h1 h2
    h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies365 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨74, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause365 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule366 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyParacompactSpace X] :
    ParacompactSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilyParacompact_paracompact
private theorem clause366 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ (ParacompactSpace X) :=
  (Classical.em (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h0 ↦ Or.inr (@rule366
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies366 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨74, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause366 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule367 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilyParacompactSpace X] [T2Space X] :
    CompletelyNormalSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilyParacompact_t2_completelyNormal
private theorem clause367 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ ¬(T2Space X) ∨ (CompletelyNormalSpace X)
    :=
  (Classical.em (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (T2Space X)).elim (fun h1 ↦ Or.inr (@rule367 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies367 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨74, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause367 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule368 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilySeparableSpace X] :
    TopologyByExample.CountablyTightSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilySeparable_countablyTight
private theorem clause368 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilySeparableSpace X) ∨ (TopologyByExample.CountablyTightSpace X)
    :=
  (Classical.em (TopologyByExample.HereditarilySeparableSpace X)).elim (fun h0 ↦ Or.inr (@rule368 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies368 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨75, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause368 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule369 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.HereditarilySeparableSpace X] :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CompactHausdorff.hereditarilySeparable_separable
private theorem clause369 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.HereditarilySeparableSpace X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.HereditarilySeparableSpace X)).elim (fun h0 ↦ Or.inr (@rule369 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies369 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨75, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause369 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule370 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.AbelianHomeomorphismGroup X] :
    TopologyByExample.UniquelyHomogeneousSpace X :=
    TopologyByExample.HomeoGroups.homogeneous_abelian_uniquelyHomogeneous
private theorem clause370 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.AbelianHomeomorphismGroup X) ∨
    (TopologyByExample.UniquelyHomogeneousSpace X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule370 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies370 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause370 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule371 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.CountableHomeomorphismGroup X] :
    Countable X :=
    TopologyByExample.HomeoGroups.homogeneous_countableHomeo_countable
private theorem clause371 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.CountableHomeomorphismGroup X) ∨ (Countable X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule371 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies371 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause371 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule372 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.FiniteHomeomorphismGroup X] :
    Finite X :=
    TopologyByExample.HomeoGroups.homogeneous_finiteHomeo_finite
private theorem clause372 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.FiniteHomeomorphismGroup X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule372 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies372 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨55, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause372 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule373 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.HasDispersionPoint X] [T1Space X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.homogeneous_hasDispersionPoint_t1_subsingleton
private theorem clause373 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.HasDispersionPoint X) ∨ ¬(T1Space X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h2 ↦ Or.inr (@rule373 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies373 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause373 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule374 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.HasIsolatedPoint X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.homogeneous_hasIsolatedPoint_discrete
private theorem clause374 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim (fun h1 ↦ Or.inr (@rule374 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies374 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause374 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
