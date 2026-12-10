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
open Set Filter Topology Cardinal PolishSpaces

private theorem rule375 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
    TopologyByExample.HomeoGroups.homogeneous_finitelyManyOrbits
private theorem clause375 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr (@rule375 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies375 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨59, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause375 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule376 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X] :
    TopologyByExample.OpenOrbitsSpace X :=
    TopologyByExample.HomeoGroups.homogeneous_openOrbits
private theorem clause376 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ (TopologyByExample.OpenOrbitsSpace X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr (@rule376 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies376 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause376 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule377 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    (h2 : ¬(WeaklyLocallyCompactSpace X)) :
    TopologyByExample.NowhereLocallyCompactSpace X :=
    TopologyByExample.homogeneous_not_weaklyLocallyCompact_nowhereLocallyCompact h2
private theorem clause377 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ (WeaklyLocallyCompactSpace X) ∨ (TopologyByExample.NowhereLocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (WeaklyLocallyCompactSpace X)).elim Or.inl (fun h1 ↦ Or.inr (@rule377 X ‹TopologicalSpace X› h0
    h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies377 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true), (⟨93, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause377 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule378 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.RigidSpace X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.homogeneous_rigid_subsingleton
private theorem clause378 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.RigidSpace X)).elim (fun h1 ↦ Or.inr (@rule378 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies378 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause378 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule379 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [TopologyByExample.ScatteredSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.homogeneous_scattered_discrete
private theorem clause379 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule379 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies379 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause379 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule380 (X : Type u) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X]
    [SigmaCompactSpace X] [T2Space X] [BaireSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.PolishSpaces.homogeneous_sigmaCompact_t2_baire_locallyCompact
private theorem clause380 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HomogeneousSpace
    X) ∨ ¬(SigmaCompactSpace X) ∨ ¬(T2Space X) ∨ ¬(BaireSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SigmaCompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (BaireSpace X)).elim (fun h3 ↦ Or.inr (@rule380 X ‹TopologicalSpace X› h0 h1 h2
    h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies380 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause380 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule381 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [CompletelyNormalSpace X] :
    TopologyByExample.HereditarilyConnectedSpace X :=
    TopologyByExample.hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace
private theorem clause381 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(CompletelyNormalSpace X) ∨ (TopologyByExample.HereditarilyConnectedSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompletelyNormalSpace X)).elim (fun h1 ↦ Or.inr (@rule381 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies381 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨72, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause381 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule382 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
    TopologyByExample.countableChainCondition_of_preirreducibleSpace
private theorem clause382 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨ (∀ S :
    Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr (@rule382 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies382 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause382 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule383 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] :
    ExtremallyDisconnected X :=
    TopologyByExample.extremallyDisconnected_of_preirreducibleSpace
private theorem clause383 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    (ExtremallyDisconnected X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr (@rule383 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies383 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨50, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause383 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule384 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    inferInstance
private theorem clause384 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr (@rule384 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies384 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨123, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause384 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule385 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologyByExample.HasIsolatedPoint X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_preirreducibleSpace_of_hasIsolatedPoint
private theorem clause385 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(TopologyByExample.HasIsolatedPoint X) ∨ (LocallyPathConnectedSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim (fun h1 ↦ Or.inr (@rule385 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies385 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause385 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule386 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologyByExample.HasIsolatedPoint X] :
    TopologyByExample.PathPreconnectedSpace X :=
    TopologyByExample.pathPreconnectedSpace_of_preirreducibleSpace_of_hasIsolatedPoint
private theorem clause386 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim (fun h1 ↦ Or.inr (@rule386 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies386 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause386 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule387 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologyByExample.HasIsolatedPoint X] :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.separableSpace_of_preirreducibleSpace_of_hasIsolatedPoint
private theorem clause387 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(TopologyByExample.HasIsolatedPoint X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim (fun h1 ↦ Or.inr (@rule387 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies387 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause387 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule388 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologyByExample.LocallyRelativelyCompactSpace X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_preirreducibleSpace_of_locallyRelativelyCompactSpace
private theorem clause388 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(TopologyByExample.LocallyRelativelyCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyRelativelyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule388 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies388 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨88, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause388 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule389 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] [RegularSpace X] :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_preirreducibleSpace_of_regularSpace
private theorem clause389 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(RegularSpace X) ∨ (IndiscreteTopology X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace
    X)).elim (fun h1 ↦ Or.inr (@rule389 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies389 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause389 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule390 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologyByExample.SemiregularSpace X] :
    IndiscreteTopology X :=
    TopologyByExample.indiscreteTopology_of_preirreducibleSpace_of_semiregularSpace
private theorem clause390 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    ¬(TopologyByExample.SemiregularSpace X) ∨ (IndiscreteTopology X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SemiregularSpace X)).elim (fun h1 ↦ Or.inr (@rule390 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies390 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨112, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause390 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule391 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] [T2Space X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_preirreducibleSpace_of_t2Space
private theorem clause391 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨ ¬(T2Space
    X) ∨ (Subsingleton X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim
    (fun h1 ↦ Or.inr (@rule391 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies391 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause391 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule392 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X]
    [TopologyByExample.ArcConnectedSpace X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
    TopologyByExample.ArcExampleCoverage.indiscrete_local_general
private theorem clause392 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    ¬(TopologyByExample.ArcConnectedSpace X) ∨ (TopologyByExample.LocallyArcConnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule392 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies392 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause392 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule393 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    PreconnectedSpace X :=
    TopologyByExample.IndiscreteTopology.preconnectedSpace
private theorem clause393 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (PreconnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule393 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies393 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause393 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule394 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    CompactSpace X :=
    inferInstance
private theorem clause394 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (CompactSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule394 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies394 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause394 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule395 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    PreirreducibleSpace X :=
    TopologyByExample.preirreducibleSpace_of_indiscreteTopology
private theorem clause395 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (PreirreducibleSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule395 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies395 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause395 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule396 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    LocallyPathConnectedSpace X :=
    inferInstance
private theorem clause396 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule396 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies396 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause396 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule397 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologicalSpace.NoetherianSpace X :=
    TopologyByExample.indiscrete_noetherianSpace
private theorem clause397 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologicalSpace.NoetherianSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule397 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies397 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨91, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause397 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule398 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.PathPreconnectedSpace X :=
    inferInstance
private theorem clause398 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule398 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies398 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause398 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule399 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    SecondCountableTopology X :=
    inferInstance
private theorem clause399 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (SecondCountableTopology X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule399 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies399 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause399 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule400 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    SeqCompactSpace X :=
    inferInstance
private theorem clause400 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (SeqCompactSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule400 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies400 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨115, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause400 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule401 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.StronglyTwoHomogeneousSpace X :=
    TopologyByExample.indiscrete_stronglyTwoHomogeneous
private theorem clause401 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologyByExample.StronglyTwoHomogeneousSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule401 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies401 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨122, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause401 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule402 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.StronglyLocallyHomogeneousSpace X :=
    TopologyByExample.indiscrete_stronglyLocallyHomogeneous
private theorem clause402 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologyByExample.StronglyLocallyHomogeneousSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule402 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies402 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨124, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause402 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule403 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.UltraconnectedSpace X :=
    inferInstance
private theorem clause403 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologyByExample.UltraconnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule403 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies403 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨138, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause403 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule404 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    ZeroDimensionalSpace X :=
    inferInstance
private theorem clause404 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (ZeroDimensionalSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule404 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies404 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause404 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule405 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X]
    [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_indiscrete_of_locallyArcConnectedSpace
private theorem clause405 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule405 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies405 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause405 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule406 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.indiscrete_nonempty_admitsTopologicalGroupStructure
private theorem clause406 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ ¬(Nonempty X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim Or.inl (fun h1 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1 (@rule406 X ‹TopologicalSpace X› h0
    h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies406 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause406
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule407 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] (h2 :
    ¬(Subsingleton X)) :
    ¬(TopologyByExample.HasClosedPoint X) :=
    TopologyByExample.indiscrete_not_subsingleton_not_hasClosedPoint h2
private theorem clause407 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (Subsingleton X) ∨ ¬(TopologyByExample.HasClosedPoint X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (Subsingleton X)).elim
    Or.inl (fun h1 ↦ Or.inr (@rule407 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies407 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨67, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause407
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule408 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.IndiscreteTopology.perfectlyNormalSpace
private theorem clause408 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨
    (PerfectlyNormalSpace X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr (@rule408 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies408 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause408 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule409 (X : Type u) [TopologicalSpace X] [IndiscreteTopology X] [T0Space X] :
    Subsingleton X :=
    subsingleton_iff_indiscreteTopology.2 inferInstance
private theorem clause409 (X : Type u) [TopologicalSpace X] : ¬(IndiscreteTopology X) ∨ ¬(T0Space
    X) ∨ (Subsingleton X) :=
  (Classical.em (IndiscreteTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun
    h1 ↦ Or.inr (@rule409 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies409 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨79, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause409 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule410 (X : Type u) [TopologicalSpace X] [TopologyByExample.HasIsolatedPoint X] :
    ¬ IsMeagre (Set.univ : Set X) :=
    TopologyByExample.not_isMeagre_univ_of_hasIsolatedPoint
private theorem clause410 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.HasIsolatedPoint
    X) ∨ (¬ IsMeagre (Set.univ : Set X)) :=
  (Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h0 ↦ Or.inr (@rule410 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies410 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨70, of_decide_eq_true rfl⟩,
    false), (⟨110, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause410 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule411 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (h2
    : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :
    ¬(TopologyByExample.CountablyParacompactSpace X) :=
    TopologyByExample.not_countablyParacompactSpace_of_exists_closed_discrete_continuum_le h2
private theorem clause411 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) ∨
    ¬(TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ s :
    Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s)).elim (fun h1 ↦ Or.inr
    (@rule411 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies411 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause411
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule412 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (h2
    : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :
    ¬(NormalSpace X) :=
    TopologyByExample.not_normalSpace_of_exists_closed_discrete_continuum_le h2
private theorem clause412 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) ∨
    ¬(NormalSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ s :
    Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s)).elim (fun h1 ↦ Or.inr
    (@rule412 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies412 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause412
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule413 (X : Type u) [TopologicalSpace X] [TopologyByExample.KCSpace X]
    [PrespectralSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_kcSpace_of_prespectral
private theorem clause413 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.KCSpace X) ∨
    ¬(PrespectralSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.KCSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PrespectralSpace X)).elim (fun h1 ↦ Or.inr (@rule413 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies413 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨80, of_decide_eq_true rfl⟩,
    false), (⟨20, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause413 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule414 (X : Type u) [TopologicalSpace X] [TopologyByExample.KCSpace X] :
    TopologyByExample.CoherentSpace X :=
    TopologyByExample.coherentSpace_of_kcSpace
private theorem clause414 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.KCSpace X) ∨
    (TopologyByExample.CoherentSpace X) :=
  (Classical.em (TopologyByExample.KCSpace X)).elim (fun h0 ↦ Or.inr (@rule414 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies414 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨80, of_decide_eq_true rfl⟩,
    false), (⟨19, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause414 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule415 (X : Type u) [TopologicalSpace X] [TopologyByExample.KCSpace X] :
    TopologyByExample.UniqueSequentialLimitsSpace X :=
    TopologyByExample.uniqueSequentialLimitsSpace_of_kcSpace
private theorem clause415 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.KCSpace X) ∨
    (TopologyByExample.UniqueSequentialLimitsSpace X) :=
  (Classical.em (TopologyByExample.KCSpace X)).elim (fun h0 ↦ Or.inr (@rule415 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies415 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨80, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause415 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule416 (X : Type u) [TopologicalSpace X] [TopologyByExample.KCSpace X] :
    TopologyByExample.WellFilteredSpace X :=
    TopologyByExample.wellFilteredSpace_of_kcSpace
private theorem clause416 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.KCSpace X) ∨
    (TopologyByExample.WellFilteredSpace X) :=
  (Classical.em (TopologyByExample.KCSpace X)).elim (fun h0 ↦ Or.inr (@rule416 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies416 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨80, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause416 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule417 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] (h2 :
    ¬(CompactSpace X)) [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] (h6 :
    ¬(TopologyByExample.HasIsolatedPoint X)) :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    TopologyByExample.PolishSpaces.countableDenseHomogeneous_of_locallyCompact_not_compact
      h2 h6
private theorem clause417 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    (CompactSpace X) ∨ ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.CountableDenseHomogeneousSpace X)
    :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace
    X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (SecondCountableTopology X)).elim (fun h3 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h4 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim Or.inl
    (fun h5 ↦ Or.inr (@rule417 X ‹TopologicalSpace X› h0 h1 h2 h3 h4 h5)))) Or.inl)) Or.inl))
    Or.inl)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies417 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause417
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule418 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] (h2 :
    ¬(CompactSpace X)) [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] (h6 :
    ¬(TopologyByExample.HasIsolatedPoint X)) :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_of_locallyCompact_not_compact
      h2 h6
private theorem clause418 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    (CompactSpace X) ∨ ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.AdmitsTopologicalGroupStructure X)
    :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace
    X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (SecondCountableTopology X)).elim (fun h3 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h4 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim Or.inl
    (fun h5 ↦ Or.inr (@rule418 X ‹TopologicalSpace X› h0 h1 h2 h3 h4 h5)))) Or.inl)) Or.inl))
    Or.inl)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies418 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause418
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule419 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] (h2 :
    ¬(CompactSpace X)) [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] (h6 :
    ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.RigidSpace X) :=
    locallyCompact_not_compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_not_rigid
      h2 h6
private theorem clause419 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    (CompactSpace X) ∨ ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ ¬(TopologyByExample.RigidSpace X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace
    X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (SecondCountableTopology X)).elim (fun h3 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h4 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim Or.inl
    (fun h5 ↦ Or.inr (@rule419 X ‹TopologicalSpace X› h0 h1 h2 h3 h4 h5)))) Or.inl)) Or.inl))
    Or.inl)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies419 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h)) h)) h)) (clause419
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule420 (X : Type u) [TopologicalSpace X] (h1 : ∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) :
    ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) :=
    TopologyByExample.countableExtent_of_limitPointCompact h1
private theorem clause420 (X : Type u) [TopologicalSpace X] : ¬(∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) ∨ (∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s))).elim (fun h0 ↦ Or.inr (@rule420 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies420 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨81, of_decide_eq_true rfl⟩,
    false), (⟨35, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause420 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule421 (X : Type u) [TopologicalSpace X] [LindelofSpace X] [CountablyCompactSpace
    X] :
    CompactSpace X :=
    LindelofSpace.compactSpace
private theorem clause421 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(CountablyCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CountablyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule421 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies421 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause421 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule422 (X : Type u) [TopologicalSpace X] [LindelofSpace X]
    [TopologyByExample.CountablyMetacompactSpace X] :
    TopologyByExample.MetacompactSpace X :=
    TopologyByExample.metacompactSpace_of_lindelofSpace_of_countablyMetacompactSpace
private theorem clause422 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(TopologyByExample.CountablyMetacompactSpace X) ∨ (TopologyByExample.MetacompactSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyMetacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule422 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies422 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause422 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule423 (X : Type u) [TopologicalSpace X] [LindelofSpace X]
    [TopologyByExample.CountablyParacompactSpace X] :
    ParacompactSpace X :=
    TopologyByExample.paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace
private theorem clause423 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(TopologyByExample.CountablyParacompactSpace X) ∨ (ParacompactSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyParacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule423 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies423 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause423 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule424 (X : Type u) [TopologicalSpace X] [LindelofSpace X] :
    ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) :=
    TopologyByExample.countableExtent_of_lindelofSpace
private theorem clause424 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨ (∀ s : Set X, ¬
    s.Countable → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr (@rule424 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies424 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨35, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause424 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule425 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [LindelofSpace X] :
    TopologicalSpace.SeparableSpace X :=
    inferInstance
private theorem clause425 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ ¬(LindelofSpace X) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LindelofSpace X)).elim (fun h1 ↦ Or.inr (@rule425 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies425 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause425 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule426 (X : Type u) [TopologicalSpace X] [LindelofSpace X] [PerfectlyNormalSpace
    X] :
    HereditarilyLindelofSpace X :=
    TopologyByExample.hereditarilyLindelofSpace_of_lindelofSpace_of_perfectlyNormalSpace
private theorem clause426 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(PerfectlyNormalSpace X) ∨ (HereditarilyLindelofSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (PerfectlyNormalSpace
    X)).elim (fun h1 ↦ Or.inr (@rule426 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies426 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause426 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule427 (X : Type u) [TopologicalSpace X] [LindelofSpace X]
    [WeaklyLocallyCompactSpace X] :
    SigmaCompactSpace X :=
    TopologyByExample.sigmaCompactSpace_of_lindelofSpace_of_weaklyLocallyCompactSpace
private theorem clause427 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (SigmaCompactSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule427 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies427 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause427 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule428 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    FirstCountableTopology X :=
    TopologyByExample.firstCountableTopology_of_linearlyOrderable_of_ccc h1 h2
private theorem clause428 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (FirstCountableTopology X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h1 ↦ Or.inr (@rule428 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies428 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause428 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule429 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    HereditarilyLindelofSpace X :=
    TopologyByExample.hereditarilyLindelofSpace_of_linearlyOrderable_of_ccc h1 h2
private theorem clause429 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (HereditarilyLindelofSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h1 ↦ Or.inr (@rule429 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies429 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause429 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule430 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) [PreconnectedSpace X] :
    LocallyConnectedSpace X :=
    TopologyByExample.locallyConnectedSpace_of_exists_linearOrder h1
private theorem clause430 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(PreconnectedSpace X) ∨ (LocallyConnectedSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule430 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies430 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause430 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule431 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace.SeparableSpace X] (h3 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)
    :
    SecondCountableTopology X :=
    TopologyByExample.secondCountableTopology_of_linearlyOrderable_of_preconnected_of_separable h3
private theorem clause431 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(TopologicalSpace.SeparableSpace X) ∨ ¬(∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)
    ∨ (SecondCountableTopology X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h2 ↦ Or.inr (@rule431 X ‹TopologicalSpace X› h0 h1
    h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies431 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause431 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule432 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) [TopologyByExample.CountablyTightSpace X] :
    FirstCountableTopology X :=
    TopologyByExample.CompactHausdorff.linearlyOrderable_countablyTight_firstCountable h1
private theorem clause432 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(TopologyByExample.CountablyTightSpace X) ∨
    (FirstCountableTopology X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.CountablyTightSpace X)).elim (fun h1 ↦ Or.inr (@rule432 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies432 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause432 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule433 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) [CountablyCompactSpace X] :
    SeqCompactSpace X :=
    TopologyByExample.seqCompactSpace_of_exists_linearOrder h1
private theorem clause433 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(CountablyCompactSpace X) ∨ (SeqCompactSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (CountablyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule433 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies433 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause433 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule434 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) :
    CompletelyNormalSpace X :=
    by obtain ⟨o, h⟩ := h1; have : OrderTopology X := h; exact OrderTopology.completelyNormalSpace
private theorem clause434 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    (@rule434 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies434 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause434 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule435 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) :
    TopologyByExample.RadialSpace X :=
    TopologyByExample.CompactHausdorff.linearlyOrderable_radial h1
private theorem clause435 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ (TopologyByExample.RadialSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    (@rule435 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies435 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨103, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause435 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule436 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) :
    T2Space X :=
    TopologyByExample.t2Space_of_exists_linearOrder h1
private theorem clause436 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ (T2Space X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    (@rule436 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies436 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause436 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule437 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) [TopologyByExample.PathPreconnectedSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_exists_linearOrder h1
private theorem clause437 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(TopologyByExample.PathPreconnectedSpace X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule437 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies437 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause437 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule438 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) [TopologicalSpace.SeparableSpace X] :
    TopologyByExample.HereditarilySeparableSpace X :=
    TopologyByExample.CompactHausdorff.linearlyOrderable_separable_hereditarilySeparable h1
private theorem clause438 (X : Type u) [TopologicalSpace X] : ¬(∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    (TopologyByExample.HereditarilySeparableSpace X) :=
  (Classical.em (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr (@rule438 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies438 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause438 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule439 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] :
    LocallyPathConnectedSpace X :=
    inferInstance
private theorem clause439 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ (LocallyPathConnectedSpace X) :=
  (Classical.em (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule439 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies439 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨84, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause439 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule440 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] (h2 : Cardinal.mk X < Cardinal.continuum) :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_locallyArcConnectedSpace_of_cardinalityLessThanContinuum
      h2
private theorem clause440 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ ¬(Cardinal.mk X < Cardinal.continuum) ∨
    (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (Cardinal.mk X < Cardinal.continuum)).elim (fun h1 ↦ Or.inr (@rule440 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies440 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨84, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause440 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule441 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_locallyArcConnectedSpace_of_scatteredSpace
private theorem clause441 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule441 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies441 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨84, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause441 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule442 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] :
    TopologyByExample.CoreCompactSpace X :=
    TopologyByExample.coreCompactSpace_of_locallyCompactSpace
private theorem clause442 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    (TopologyByExample.CoreCompactSpace X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule442 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies442 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨30, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause442 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule443 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] :
    WeaklyLocallyCompactSpace X :=
    TopologyByExample.weaklyLocallyCompactSpace_of_locallyCompactSpace
private theorem clause443 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    (WeaklyLocallyCompactSpace X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule443 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies443 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause443 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule444 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [T2Space X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.HomeoGroups.locallyCompact_locallyConnected_t2_compactOpenHomeoGroup
private theorem clause444 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    ¬(LocallyConnectedSpace X) ∨ ¬(T2Space X) ∨ (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦
    Or.inr (@rule444 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies444 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨21,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause444 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule445 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologyByExample.PunctiformSpace X] :
    TotallyDisconnectedSpace X :=
    TopologyByExample.PolishSpaces.locallyCompact_t2_punctiform_totallyDisconnected
private theorem clause445 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨ ¬(T2Space
    X) ∨ ¬(TopologyByExample.PunctiformSpace X) ∨ (TotallyDisconnectedSpace X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.PunctiformSpace X)).elim (fun h2 ↦ Or.inr
    (@rule445 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies445 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause445 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule446 (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologyByExample.WellFilteredSpace X] :
    BaireSpace X :=
    TopologyByExample.baireSpace_of_locallyCompact_of_wellFiltered
private theorem clause446 (X : Type u) [TopologicalSpace X] : ¬(LocallyCompactSpace X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ (BaireSpace X) :=
  (Classical.em (LocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr (@rule446 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies446 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause446 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule447 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X]
    [TopologyByExample.TotallyPathDisconnectedSpace X] :
    DiscreteTopology X :=
    PolishSpaces.locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete
private theorem clause447 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(LocallyConnectedSpace X) ∨
    ¬(TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.TotallyPathDisconnectedSpace X)).elim (fun h2 ↦ Or.inr (@rule447 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies447 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause447 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule448 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.CountableDenseHomogeneousSpace X]
    (h4 : ¬(TopologyByExample.HasIsolatedPoint X)) :
    TopologyByExample.HomogeneousSpace X :=
    PolishSpaces.locallyConnected_embeddableInRealLine_cdh_noIsolatedPoint_homogeneous
      h4
private theorem clause448 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (TopologyByExample.HasIsolatedPoint X)
    ∨ (TopologyByExample.HomogeneousSpace X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h3 ↦ Or.inr (@rule448 X
    ‹TopologicalSpace X› h0 h1 h2 h3)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies448 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨70,
    of_decide_eq_true rfl⟩, true), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause448 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule449 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [TopologyByExample.EmbeddableInRealLine X] :
    LocallyCompactSpace X :=
    TopologyByExample.PolishSpaces.locallyConnected_embeddableInRealLine_locallyCompact
private theorem clause449 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule449 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies449 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause449 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule450 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [TotallyDisconnectedSpace X] :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_locallyConnectedSpace
private theorem clause450 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(TotallyDisconnectedSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule450 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies450 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause450 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule451 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [ZeroDimensionalSpace X] :
    AlexandrovDiscrete X :=
    TopologyByExample.alexandrovDiscrete_of_locallyConnectedSpace
private theorem clause451 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (AlexandrovDiscrete X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h1 ↦ Or.inr (@rule451 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies451 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause451 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule452 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [ZeroDimensionalSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace
private theorem clause452 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (LocallyPathConnectedSpace X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h1 ↦ Or.inr (@rule452 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies452 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause452 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule453 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [ZeroDimensionalSpace X] :
    ParacompactSpace X :=
    TopologyByExample.paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace
private theorem clause453 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (ParacompactSpace X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h1 ↦ Or.inr (@rule453 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies453 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause453 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule454 (X : Type u) [TopologicalSpace X] [LocallyConnectedSpace X]
    [ZeroDimensionalSpace X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional
private theorem clause454 (X : Type u) [TopologicalSpace X] : ¬(LocallyConnectedSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (PerfectlyNormalSpace X) :=
  (Classical.em (LocallyConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h1 ↦ Or.inr (@rule454 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies454 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause454 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule455 (X : Type u) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    LocallyConnectedSpace X :=
    inferInstance
private theorem clause455 (X : Type u) [TopologicalSpace X] : ¬(LocallyPathConnectedSpace X) ∨
    (LocallyConnectedSpace X) :=
  (Classical.em (LocallyPathConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule455 X ‹TopologicalSpace
    X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies455 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨87, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause455 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule456 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.LocallyRelativelyCompactSpace X] :
    WeaklyLocallyCompactSpace X :=
    inferInstance
private theorem clause456 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.LocallyRelativelyCompactSpace X) ∨ (WeaklyLocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.LocallyRelativelyCompactSpace X)).elim (fun h0 ↦ Or.inr
    (@rule456 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies456 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨88, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause456 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule457 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Countable
    X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.CompactHausdorff.mazurkiewicz_sierpinski_countable_compact_t2
private theorem clause457 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(Countable X) ∨ (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (Countable X)).elim (fun h2 ↦ Or.inr (@rule457 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies457 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨83,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause457 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule458 (X : Type u) [TopologicalSpace X] [TopologyByExample.MetacompactSpace X]
    [CountablyCompactSpace X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_metacompactSpace_of_countablyCompactSpace
private theorem clause458 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.MetacompactSpace
    X) ∨ ¬(CountablyCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (TopologyByExample.MetacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CountablyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule458 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies458 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨89, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause458 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule459 (X : Type u) [TopologicalSpace X] [TopologyByExample.MetacompactSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
    inferInstance
private theorem clause459 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.MetacompactSpace
    X) ∨ (TopologyByExample.CountablyMetacompactSpace X) :=
  (Classical.em (TopologyByExample.MetacompactSpace X)).elim (fun h0 ↦ Or.inr (@rule459 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies459 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨89, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause459 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule460 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    FirstCountableTopology X :=
    inferInstance
private theorem clause460 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (FirstCountableTopology X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule460 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies460 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause460 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule461 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
    TopologyByExample.CompactHausdorff.metrizable_hereditarilyParacompact
private theorem clause461 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (TopologyByExample.HereditarilyParacompactSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule461 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies461 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨74, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause461 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule462 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    ParacompactSpace X :=
    TopologyByExample.paracompactSpace_of_pseudoMetrizableSpace
private theorem clause462 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (ParacompactSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule462 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies462 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause462 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule463 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    PerfectlyNormalSpace X :=
    inferInstance
private theorem clause463 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (PerfectlyNormalSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule463 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies463 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause463 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule464 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    RegularSpace X :=
    inferInstance
private theorem clause464 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (RegularSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule464 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies464 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause464 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule465 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.SigmaLocallyFiniteBase X :=
    TopologyByExample.sigmaLocallyFiniteBase_of_metrizableSpace
private theorem clause465 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (TopologyByExample.SigmaLocallyFiniteBase X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule465 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies465 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause465 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule466 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.SubmetrizableSpace X :=
    TopologyByExample.SubmetrizableSpace.of_metrizableSpace
private theorem clause466 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (TopologyByExample.SubmetrizableSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule466 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies466 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨125, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause466 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule467 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    T2Space X :=
    inferInstance
private theorem clause467 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ (T2Space X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule467 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies467 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause467 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule468 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SeqCompactSpace X] :
    CompactSpace X :=
    letI := TopologicalSpace.pseudoMetrizableSpaceUniformity X; haveI :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X;
      compactSpace_iff_seqCompactSpace.mpr inferInstance
private theorem clause468 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ ¬(SeqCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SeqCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule468 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies468 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause468 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule469 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [WeaklyLocallyCompactSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
    TopologyByExample.isCompletelyMetrizableSpace_of_metrizableSpace_of_weaklyLocallyCompactSpace
private theorem clause469 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ ¬(WeaklyLocallyCompactSpace X) ∨ (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (WeaklyLocallyCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule469 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies469 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause469 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule470 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [ZeroDimensionalSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] [Nonempty X] :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    PolishSpaces.nowhereLocallyCompact_zeroDimensional_polish_countableDenseHomogeneous
private theorem clause470 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    (TopologyByExample.CountableDenseHomogeneousSpace X) ∨ ¬(Nonempty X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim Or.inl (fun h4 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h5 ↦ False.elim (h4 (@rule470 X ‹TopologicalSpace X› h0
    h1 h2 h3 h5))) id)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies470 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h))
    h)) (clause470 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule471 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [ZeroDimensionalSpace X] [TopologyByExample.NowhereLocallyCompactSpace X] [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    PolishSpaces.nowhereLocallyCompact_zeroDimensional_polish_admitsTopologicalGroupStructure
private theorem clause471 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ ¬(Nonempty X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim Or.inl (fun h4 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h5 ↦ False.elim (h4 (@rule471 X ‹TopologicalSpace X› h0
    h1 h2 h3 h5))) id)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies471 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h))
    h)) (clause471 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule472 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [ZeroDimensionalSpace X] [TopologyByExample.NowhereLocallyCompactSpace X]
    [TopologyByExample.RigidSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.nowhereLocallyCompact_zeroDimensional_polish_rigid_discrete
private theorem clause472 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(TopologyByExample.NowhereLocallyCompactSpace X) ∨
    ¬(TopologyByExample.RigidSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (ZeroDimensionalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.NowhereLocallyCompactSpace X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.RigidSpace X)).elim (fun h4 ↦ Or.inr (@rule472 X ‹TopologicalSpace X› h0 h1
    h2 h3 h4)) Or.inl)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies472 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false
    (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h))
    h)) (clause472 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule473 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [AlexandrovDiscrete X] [TopologyByExample.DSpace X] :
    Finite X :=
    TopologyByExample.finite_of_noetherian_of_alexandrov_of_dSpace
private theorem clause473 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ ¬(AlexandrovDiscrete X) ∨ ¬(TopologyByExample.DSpace X) ∨ (Finite X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (AlexandrovDiscrete X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.DSpace X)).elim
    (fun h2 ↦ Or.inr (@rule473 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies473 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause473 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule474 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologicalSpace.NoetherianSpace X] [TopologyByExample.CSpace X] :
    TopologyByExample.BSpace X :=
    TopologyByExample.bSpace_of_noetherian_of_cSpace
private theorem clause474 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologicalSpace.NoetherianSpace X) ∨ ¬(TopologyByExample.CSpace X) ∨
    (TopologyByExample.BSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologicalSpace.NoetherianSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.CSpace X)).elim (fun h2 ↦ Or.inr
    (@rule474 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies474 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨9,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause474 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule475 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] :
    TopologyByExample.CoherentSpace X :=
    TopologyByExample.coherentSpace_of_noetherianSpace
private theorem clause475 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ (TopologyByExample.CoherentSpace X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr (@rule475 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies475 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨19, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause475 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule476 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] :
    PrespectralSpace X :=
    inferInstance
private theorem clause476 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ (PrespectralSpace X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr (@rule476 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies476 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨20, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause476 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule477 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] :
    CompactSpace X :=
    inferInstance
private theorem clause477 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ (CompactSpace X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr (@rule477 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies477 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause477 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule478 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [TopologyByExample.KCSpace X] :
    Finite X :=
    TopologyByExample.finite_of_noetherian_of_kcSpace
private theorem clause478 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ ¬(TopologyByExample.KCSpace X) ∨ (Finite X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.KCSpace X)).elim (fun h1 ↦ Or.inr (@rule478 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies478 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨80, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause478 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule479 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologicalSpace.NoetherianSpace X] [SecondCountableTopology X] :
    Countable X :=
    TopologyByExample.countable_of_noetherian_of_secondCountable_of_t0
private theorem clause479 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologicalSpace.NoetherianSpace X) ∨ ¬(SecondCountableTopology X) ∨ (Countable X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (TopologicalSpace.NoetherianSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr
    (@rule479 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies479 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause479 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule480 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [TopologyByExample.SoberSpace X] [FirstCountableTopology X] :
    Countable X :=
    TopologyByExample.countable_of_noetherian_of_sober_of_firstCountable
private theorem clause480 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ ¬(TopologyByExample.SoberSpace X) ∨ ¬(FirstCountableTopology X) ∨ (Countable X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SoberSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (FirstCountableTopology
    X)).elim (fun h2 ↦ Or.inr (@rule480 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies480 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause480 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule481 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [TopologyByExample.SoberSpace X] [TopologyByExample.TDSpace X] :
    Finite X :=
    TopologyByExample.finite_of_noetherian_of_sober_of_tdSpace
private theorem clause481 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ ¬(TopologyByExample.SoberSpace X) ∨ ¬(TopologyByExample.TDSpace X) ∨ (Finite X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SoberSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.TDSpace X)).elim (fun h2 ↦ Or.inr (@rule481 X ‹TopologicalSpace X› h0 h1
    h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies481 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause481 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule482 (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    [TopologyByExample.TDSpace X] [TopologyByExample.DSpace X] [FirstCountableTopology X] :
    Countable X :=
    TopologyByExample.countable_of_noetherian_of_tdSpace_of_dSpace_of_firstCountable
private theorem clause482 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.NoetherianSpace
    X) ∨ ¬(TopologyByExample.TDSpace X) ∨ ¬(TopologyByExample.DSpace X) ∨ ¬(FirstCountableTopology
    X) ∨ (Countable X) :=
  (Classical.em (TopologicalSpace.NoetherianSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.TDSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.DSpace
    X)).elim (fun h2 ↦ Or.inr ((Classical.em (FirstCountableTopology X)).elim (fun h3 ↦ Or.inr
    (@rule482 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies482 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨91, of_decide_eq_true rfl⟩,
    false), (⟨127, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause482 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule483 (X : Type u) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    TopologyByExample.PolishSpaces.nonempty_subsingleton_admitsTopologicalGroupStructure
private theorem clause483 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ ¬(Nonempty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim Or.inl (fun h1 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1 (@rule483 X ‹TopologicalSpace X› h0
    h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies483 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause483
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule484 (X : Type u) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    ContractibleSpace X :=
    TopologyByExample.PolishSpaces.nonempty_subsingleton_contractible
private theorem clause484 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (ContractibleSpace X) ∨ ¬(Nonempty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em (ContractibleSpace X)).elim
    Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1 (@rule484 X
    ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies484 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause484
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule485 (X : Type u) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.HasDispersionPoint X :=
    inferInstance
private theorem clause485 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HasDispersionPoint X) ∨ ¬(Nonempty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty
    X)).elim (fun h2 ↦ False.elim (h1 (@rule485 X ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies485 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause485
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule486 (X : Type u) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.FixedPointProperty X :=
    TopologyByExample.PolishSpaces.nonempty_subsingleton_fixedPointProperty
private theorem clause486 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FixedPointProperty X) ∨ ¬(Nonempty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FixedPointProperty X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty
    X)).elim (fun h2 ↦ False.elim (h1 (@rule486 X ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies486 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨61, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause486
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule487 (X : Type u) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.HasIsolatedPoint X :=
    TopologyByExample.PolishSpaces.nonempty_subsingleton_hasIsolatedPoint
private theorem clause487 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ ¬(Nonempty X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty
    X)).elim (fun h2 ↦ False.elim (h1 (@rule487 X ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies487 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause487
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule488 (X : Type u) [TopologicalSpace X] (h1 : ¬ IsMeagre (Set.univ : Set X))
    [PreirreducibleSpace X] [TopologyByExample.CountablyMetacompactSpace X] :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_countablyMetacompact_of_nonmeagre h1
private theorem clause488 (X : Type u) [TopologicalSpace X] : ¬(¬ IsMeagre (Set.univ : Set X)) ∨
    ¬(PreirreducibleSpace X) ∨ ¬(TopologyByExample.CountablyMetacompactSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (¬ IsMeagre (Set.univ : Set X))).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreirreducibleSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyMetacompactSpace X)).elim (fun h2 ↦ Or.inr (@rule488 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies488 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨110, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause488 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule489 (X : Type u) [TopologicalSpace X] [NormalSpace X] [PreconnectedSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_normal_preconnected_locallyArcConnected
private theorem clause489 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨
    (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (PreconnectedSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h2 ↦
    Or.inr (@rule489 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies489 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause489 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule490 (X : Type u) [TopologicalSpace X] [NormalSpace X]
    [TopologyByExample.CountablyMetacompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
    TopologyByExample.countablyParacompactSpace_of_normal_countablyMetacompact
private theorem clause490 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(TopologyByExample.CountablyMetacompactSpace X) ∨ (TopologyByExample.CountablyParacompactSpace
    X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyMetacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule490 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies490 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause490 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule491 (X : Type u) [TopologicalSpace X] [NormalSpace X] [T2Space X]
    [SigmaCompactSpace X] [TotallyDisconnectedSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.SigmaCompactSeparation.zeroDimensionalSpace_of_sigmaCompactSpace
private theorem clause491 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨ ¬(T2Space X) ∨
    ¬(SigmaCompactSpace X) ∨ ¬(TotallyDisconnectedSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SigmaCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TotallyDisconnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule491 X ‹TopologicalSpace X› h0 h1 h2
    h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies491 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause491 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule492 (X : Type u) [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    [PreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_normalSpace_of_paracompactSpace_of_scatteredSpace
private theorem clause492 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(ParacompactSpace X) ∨ ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ParacompactSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (PreconnectedSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h3 ↦ Or.inr (@rule492 X ‹TopologicalSpace X› h0
    h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies492 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause492 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule493 (X : Type u) [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] :
    TopologyByExample.FullyT4Space X :=
    TopologyByExample.fullyT4Space_of_normalSpace_of_paracompactSpace
private theorem clause493 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(ParacompactSpace X) ∨ (TopologyByExample.FullyT4Space X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ParacompactSpace X)).elim
    (fun h1 ↦ Or.inr (@rule493 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies493 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause493 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule494 (X : Type u) [TopologicalSpace X] [NormalSpace X]
    [TopologyByExample.PseudocompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
    TopologyByExample.limitPointCompact_of_normalSpace_of_pseudocompactSpace
private theorem clause494 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(TopologyByExample.PseudocompactSpace X) ∨ (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PseudocompactSpace X)).elim (fun h1 ↦ Or.inr (@rule494 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies494 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause494 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule495 (X : Type u) [TopologicalSpace X] [NormalSpace X] [R0Space X] :
    CompletelyRegularSpace X :=
    inferInstance
private theorem clause495 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨ ¬(R0Space X) ∨
    (CompletelyRegularSpace X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (R0Space X)).elim (fun h1 ↦
    Or.inr (@rule495 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies495 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause495 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule496 (X : Type u) [TopologicalSpace X] [NormalSpace X]
    [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.UltraconnectedSpace X :=
    TopologyByExample.ultraconnectedSpace_of_normalSpace_of_stronglyConnectedSpace
private theorem clause496 (X : Type u) [TopologicalSpace X] : ¬(NormalSpace X) ∨
    ¬(TopologyByExample.StronglyConnectedSpace X) ∨ (TopologyByExample.UltraconnectedSpace X) :=
  (Classical.em (NormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.StronglyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule496 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies496 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨123, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause496 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule497 (X : Type u) [TopologicalSpace X] [T1Space X] (h2 :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X)) :
    TopologyByExample.SequentiallyDiscreteSpace X :=
    TopologyByExample.CompactHausdorff.not_hasNontrivialConvergentSequence_t1_sequentiallyDiscrete
      h2
private theorem clause497 (X : Type u) [TopologicalSpace X] : ¬(T1Space X) ∨
    (TopologyByExample.HasNontrivialConvergentSequence X) ∨
    (TopologyByExample.SequentiallyDiscreteSpace X) :=
  (Classical.em (T1Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasNontrivialConvergentSequence X)).elim Or.inl (fun h1 ↦ Or.inr (@rule497 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies497 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨71, of_decide_eq_true rfl⟩, true), (⟨116, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause497 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule498 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologyByExample.EmbeddableInRealLine X]
    [TopologyByExample.CountableDenseHomogeneousSpace X] (h4 : ¬(LocallyCompactSpace X)) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    PolishSpaces.not_locallyCompact_embeddableInRealLine_cdh_polish_linearlyOrderable
      h4
private theorem clause498 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologyByExample.EmbeddableInRealLine X)
    ∨ ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (LocallyCompactSpace X) ∨ (∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim Or.inl (fun h3 ↦ Or.inr (@rule498 X ‹TopologicalSpace X› h0 h1 h2
    h3)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies498 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause498 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule499 (X : Type u) [TopologicalSpace X] (h1 : ¬(TopologicalSpace.SeparableSpace
    X)) :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    TopologyByExample.not_separable_countableDenseHomogeneous h1
private theorem clause499 (X : Type u) [TopologicalSpace X] : (TopologicalSpace.SeparableSpace X)
    ∨ (TopologyByExample.CountableDenseHomogeneousSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule499 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies499 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    true), (⟨33, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause499 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
