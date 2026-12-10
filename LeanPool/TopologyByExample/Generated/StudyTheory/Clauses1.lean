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

private theorem rule0 (X : Type u) [TopologicalSpace X] [TopologyByExample.AcyclicSpace X] :
    PreconnectedSpace X :=
    TopologyByExample.CWComplexes.acyclic_connected
private theorem clause0 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AcyclicSpace X) ∨
    (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.AcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule0 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies0 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause0 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule1 (X : Type u) [TopologicalSpace X] [TopologyByExample.AcyclicSpace X] :
    TopologyByExample.FinitelyGeneratedHomologySpace X :=
    TopologyByExample.CWComplexes.acyclic_finitelyGeneratedHomology
private theorem clause1 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AcyclicSpace X) ∨
    (TopologyByExample.FinitelyGeneratedHomologySpace X) :=
  (Classical.em (TopologyByExample.AcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule1 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies1 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨58, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause1 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule2 (X : Type u) [TopologicalSpace X] [TopologyByExample.AcyclicSpace X] :
    TopologyByExample.RationallyAcyclicSpace X :=
    TopologyByExample.CWComplexes.acyclic_rationallyAcyclic
private theorem clause2 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AcyclicSpace X) ∨
    (TopologyByExample.RationallyAcyclicSpace X) :=
  (Classical.em (TopologyByExample.AcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule2 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies2 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨104, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause2 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule3 (X : Type u) [TopologicalSpace X] [TopologyByExample.AcyclicSpace X] :
    TopologyByExample.TorsionFreeHomologySpace X :=
    TopologyByExample.CWComplexes.acyclic_torsionFreeHomology
private theorem clause3 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AcyclicSpace X) ∨
    (TopologyByExample.TorsionFreeHomologySpace X) :=
  (Classical.em (TopologyByExample.AcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule3 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies3 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨132, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause3 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule4 (X : Type u) [TopologicalSpace X] [TopologyByExample.AcyclicSpace X] :
    TopologyByExample.TrivialFirstHomologySpace X :=
    TopologyByExample.CWComplexes.acyclic_trivialFirstHomology
private theorem clause4 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AcyclicSpace X) ∨
    (TopologyByExample.TrivialFirstHomologySpace X) :=
  (Classical.em (TopologyByExample.AcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule4 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies4 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨137, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause4 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule5 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X]
    [TopologyByExample.HomeomorphismFixedPointProperty X] :
    Subsingleton X :=
    TopologyByExample.HomeoGroups.admitsGroup_hfpp_subsingleton
private theorem clause5 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.HomeomorphismFixedPointProperty X)).elim (fun h1 ↦ Or.inr
    (@rule5 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies5 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨3, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause5 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule6 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    TopologyByExample.AdmitsHSpaceStructure X :=
    TopologyByExample.CWComplexes.admitsTopologicalGroupStructure_admitsHSpaceStructure
private theorem clause6 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨
    (TopologyByExample.AdmitsHSpaceStructure X) :=
  (Classical.em (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h0 ↦ Or.inr
    (@rule6 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies6 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨3, of_decide_eq_true rfl⟩,
    false), (⟨66, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause6 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule7 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] [TopologyByExample.FixedPointProperty X]
    :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_fixedPointProperty_subsingleton
private theorem clause7 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ ¬(TopologyByExample.FixedPointProperty
    X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.FixedPointProperty X)).elim (fun h1 ↦ Or.inr (@rule7 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies7 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨3, of_decide_eq_true rfl⟩,
    false), (⟨61, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause7 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule8 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    TopologyByExample.BihomogeneousSpace X :=
    TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_bihomogeneous
private theorem clause8 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) ∨ (TopologyByExample.BihomogeneousSpace
    X) :=
  (Classical.em (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim (fun h0 ↦ Or.inr
    (@rule8 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies8 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨3, of_decide_eq_true rfl⟩,
    false), (⟨12, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause8 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule9 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] :
    TopologyByExample.BSpace X :=
    TopologyByExample.bSpace_of_alexandrovDiscrete
private theorem clause9 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨
    (TopologyByExample.BSpace X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr (@rule9 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies9 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨9, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause9 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule10 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] :
    FirstCountableTopology X :=
    inferInstance
private theorem clause10 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨
    (FirstCountableTopology X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr (@rule10 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies10 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause10 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule11 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] :
    LocallyCompactSpace X :=
    inferInstance
private theorem clause11 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr (@rule11 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies11 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause11 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule12 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] :
    LocallyPathConnectedSpace X :=
    inferInstance
private theorem clause12 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr (@rule12 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies12 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause12 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule13 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] :
    TopologyByExample.PSpace X :=
    TopologyByExample.alexandrov_pSpace
private theorem clause13 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨
    (TopologyByExample.PSpace X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr (@rule13 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies13 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨96, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause13 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule14 (X : Type u) [TopologicalSpace X] [T0Space X] [AlexandrovDiscrete X] :
    TopologyByExample.TDSpace X :=
    TopologyByExample.tdSpace_of_alexandrovDiscrete
private theorem clause14 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨ ¬(AlexandrovDiscrete
    X) ∨ (TopologyByExample.TDSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (AlexandrovDiscrete X)).elim (fun
    h1 ↦ Or.inr (@rule14 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies14 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause14 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule15 (X : Type u) [TopologicalSpace X] [AlexandrovDiscrete X] [T1Space X] :
    DiscreteTopology X :=
    inferInstance
private theorem clause15 (X : Type u) [TopologicalSpace X] : ¬(AlexandrovDiscrete X) ∨ ¬(T1Space
    X) ∨ (DiscreteTopology X) :=
  (Classical.em (AlexandrovDiscrete X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun
    h1 ↦ Or.inr (@rule15 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies15 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause15 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule16 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X]
    (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable) :
    Countable X :=
    TopologyByExample.AlmostDiscreteSpace.countable h2
private theorem clause16 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ (Countable X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀
    S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim
    (fun h1 ↦ Or.inr (@rule16 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies16 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause16 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule17 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    CompletelyNormalSpace X :=
    TopologyByExample.AlmostDiscreteSpace.completelyNormalSpace
private theorem clause17 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule17 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies17 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause17 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule18 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    TopologyByExample.HomeomorphismFixedPointProperty X :=
    TopologyByExample.almostDiscrete_hfpp
private theorem clause18 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (TopologyByExample.HomeomorphismFixedPointProperty
    X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule18 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies18 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause18 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule19 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    ¬(DiscreteTopology X) :=
    TopologyByExample.AlmostDiscreteSpace.not_discreteTopology
private theorem clause19 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ ¬(DiscreteTopology X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule19 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies19 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause19 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule20 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    ¬(TopologyByExample.OpenOrbitsSpace X) :=
    TopologyByExample.almostDiscrete_not_openOrbits
private theorem clause20 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ ¬(TopologyByExample.OpenOrbitsSpace X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule20 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies20 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause20 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule21 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    TopologyByExample.ScatteredSpace X :=
    TopologyByExample.AlmostDiscreteSpace.scatteredSpace
private theorem clause21 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule21 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies21 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause21 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule22 (X : Type u) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X]
    (h2 : ¬(TopologyByExample.SemiregularSpace X)) :
    ExtremallyDisconnected X :=
    TopologyByExample.extremallyDisconnected_of_almostDiscreteSpace_of_not_semiregularSpace h2
private theorem clause22 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (TopologyByExample.SemiregularSpace X) ∨
    (ExtremallyDisconnected X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SemiregularSpace X)).elim Or.inl (fun h1 ↦ Or.inr (@rule22 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies22 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨112, of_decide_eq_true rfl⟩, true), (⟨50, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause22 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule23 (X : Type u) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X]
    [CompactSpace X] :
    Finite X :=
    TopologyByExample.AnticompactSpace.finite
private theorem clause23 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AnticompactSpace
    X) ∨ ¬(CompactSpace X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule23 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies23 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause23 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule24 (X : Type u) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X]
    [SigmaCompactSpace X] :
    Countable X :=
    TopologyByExample.AnticompactSpace.countable
private theorem clause24 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AnticompactSpace
    X) ∨ ¬(SigmaCompactSpace X) ∨ (Countable X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SigmaCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule24 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies24 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause24 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule25 (X : Type u) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X]
    [T1Space X] :
    TopologyByExample.KCSpace X :=
    TopologyByExample.kcSpace_of_anticompactSpace_of_t1Space
private theorem clause25 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AnticompactSpace
    X) ∨ ¬(T1Space X) ∨ (TopologyByExample.KCSpace X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T1Space X)).elim (fun h1 ↦ Or.inr (@rule25 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies25 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause25 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule26 (X : Type u) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X]
    [T1Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
    TopologyByExample.AnticompactSpace.sequentiallyDiscreteSpace
private theorem clause26 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AnticompactSpace
    X) ∨ ¬(T1Space X) ∨ (TopologyByExample.SequentiallyDiscreteSpace X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T1Space X)).elim (fun h1 ↦ Or.inr (@rule26 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies26 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause26 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule27 (X : Type u) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X]
    [T1Space X] [WeaklyLocallyCompactSpace X] :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_anticompactSpace_of_t1Space_of_weaklyLocallyCompactSpace
private theorem clause27 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.AnticompactSpace
    X) ∨ ¬(T1Space X) ∨ ¬(WeaklyLocallyCompactSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T1Space X)).elim (fun h1 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace X)).elim (fun h2 ↦
    Or.inr (@rule27 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies27 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause27 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule28 (X : Type u) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
    inferInstance
private theorem clause28 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ArcConnectedSpace
    X) ∨ (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (TopologyByExample.ArcConnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule28 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies28 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨7, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause28 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule29 (X : Type u) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X]
    (h2 : Cardinal.mk X < Cardinal.continuum) :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_arcConnectedSpace_of_cardinalityLessThanContinuum h2
private theorem clause29 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ArcConnectedSpace
    X) ∨ ¬(Cardinal.mk X < Cardinal.continuum) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.ArcConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (Cardinal.mk X < Cardinal.continuum)).elim (fun h1 ↦ Or.inr (@rule29 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies29 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨7, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause29 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule30 (X : Type u) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X]
    [TopologyByExample.ScatteredSpace X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_arcConnectedSpace_of_scatteredSpace
private theorem clause30 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ArcConnectedSpace
    X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.ArcConnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule30 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies30 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨7, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause30 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule31 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [FirstCountableTopology X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.arhangelskii_firstCountable_compact_t2
private theorem clause31 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(FirstCountableTopology X) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (FirstCountableTopology X)).elim (fun h2 ↦ Or.inr (@rule31 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies31 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause31 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule32 (X : Type u) [TopologicalSpace X] [TopologyByExample.BSpace X] :
    TopologyByExample.CSpace X :=
    TopologyByExample.cSpace_of_bSpace
private theorem clause32 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BSpace X) ∨
    (TopologyByExample.CSpace X) :=
  (Classical.em (TopologyByExample.BSpace X)).elim (fun h0 ↦ Or.inr (@rule32 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies32 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨9, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause32 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule33 (X : Type u) [TopologicalSpace X] [TopologyByExample.BSpace X] :
    PrespectralSpace X :=
    TopologyByExample.prespectralSpace_of_bSpace
private theorem clause33 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BSpace X) ∨
    (PrespectralSpace X) :=
  (Classical.em (TopologyByExample.BSpace X)).elim (fun h0 ↦ Or.inr (@rule33 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies33 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨9, of_decide_eq_true rfl⟩,
    false), (⟨20, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause33 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule34 (X : Type u) [TopologicalSpace X] [BaireSpace X] [Nonempty X] :
    ¬ IsMeagre (Set.univ : Set X) :=
    TopologyByExample.not_isMeagre_univ_of_baireSpace
private theorem clause34 (X : Type u) [TopologicalSpace X] : ¬(BaireSpace X) ∨ (¬ IsMeagre
    (Set.univ : Set X)) ∨ ¬(Nonempty X) :=
  (Classical.em (BaireSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (¬ IsMeagre (Set.univ : Set
    X))).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun h2 ↦ False.elim (h1
    (@rule34 X ‹TopologicalSpace X› h0 h2))) id)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies34 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨10, of_decide_eq_true rfl⟩,
    false), (⟨110, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause34 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule35 (X : Type u) [TopologicalSpace X] [BaireSpace X] (h2 : ¬(¬ IsMeagre
    (Set.univ : Set X))) :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_baireSpace_of_isMeagre_univ (not_not.mp h2)
private theorem clause35 (X : Type u) [TopologicalSpace X] : ¬(BaireSpace X) ∨ (¬ IsMeagre
    (Set.univ : Set X)) ∨ (Subsingleton X) :=
  (Classical.em (BaireSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (¬ IsMeagre (Set.univ : Set
    X))).elim Or.inl (fun h1 ↦ Or.inr (@rule35 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies35 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨10, of_decide_eq_true rfl⟩,
    false), (⟨110, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause35 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule36 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [TopologyByExample.ArcConnectedSpace X] :
    Subsingleton X :=
    TopologyByExample.BiconnectedSpace.subsingleton_of_arcConnectedSpace
private theorem clause36 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(TopologyByExample.ArcConnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule36 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies36 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause36 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule37 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] :
    PreconnectedSpace X :=
    inferInstance
private theorem clause37 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule37 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies37 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause37 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule38 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [TopologyByExample.LocallyArcConnectedSpace X] :
    DiscreteTopology X :=
    TopologyByExample.BiconnectedSpace.discreteTopology_of_locallyArcConnectedSpace
private theorem clause38 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(TopologyByExample.LocallyArcConnectedSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule38 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies38 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause38 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule39 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [LocallyConnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_locallyConnectedSpace_of_biconnectedSpace
private theorem clause39 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(LocallyConnectedSpace X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule39 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies39 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause39 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule40 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    (h2 : ¬(TopologyByExample.HasDispersionPoint X)) [TopologyByExample.ScatteredSpace X] :
    Finite X :=
    TopologyByExample.finite_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace h2
private theorem clause40 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ (TopologyByExample.HasDispersionPoint X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (Finite
    X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr (@rule40 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies40 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause40 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule41 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    (h2 : ¬(TopologyByExample.HasDispersionPoint X)) [TopologyByExample.ScatteredSpace X] :
    LocallyConnectedSpace X :=
    locallyConnectedSpace_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace
      h2
private theorem clause41 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ (TopologyByExample.HasDispersionPoint X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (LocallyConnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr (@rule41 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies41 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause41 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule42 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    (h2 : ¬(T0Space X)) :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_biconnected_not_t0 h2
private theorem clause42 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ (T0Space X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T0Space X)).elim Or.inl (fun h1 ↦ Or.inr (@rule42 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies42 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause42 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule43 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    (h2 : ¬(T0Space X)) :
    Finite X :=
    TopologyByExample.BiconnectedSpace.finite_of_not_t0 h2
private theorem clause43 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ (T0Space X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T0Space X)).elim Or.inl (fun h1 ↦ Or.inr (@rule43 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies43 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause43 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule44 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [TopologyByExample.PathPreconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_pathPreconnectedSpace_of_biconnectedSpace
private theorem clause44 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(TopologyByExample.PathPreconnectedSpace X) ∨ (TopologyByExample.StronglyConnectedSpace
    X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PathPreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule44 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies44 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause44 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule45 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_biconnectedSpace_of_scatteredSpace
private theorem clause45 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule45 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies45 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause45 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule46 (X : Type u) [TopologicalSpace X] [T2Space X]
    [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.PunctiformSpace X :=
    TopologyByExample.PolishSpaces.biconnected_t2_punctiform
private theorem clause46 (X : Type u) [TopologicalSpace X] : ¬(T2Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.PunctiformSpace X) :=
  (Classical.em (T2Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule46 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies46 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause46 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule47 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [T2Space X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    TopologyByExample.BiconnectedSpace.totallyPathDisconnectedSpace
private theorem clause47 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(T2Space X) ∨ (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T2Space X)).elim (fun h1 ↦ Or.inr (@rule47 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies47 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause47 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule48 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [T2Space X] [LocallyConnectedSpace X] :
    Subsingleton X :=
    TopologyByExample.BiconnectedSpace.subsingleton_of_locallyConnectedSpace
private theorem clause48 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(T2Space X) ∨ ¬(LocallyConnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (T2Space X)).elim (fun h1 ↦ Or.inr ((Classical.em (LocallyConnectedSpace X)).elim (fun h2 ↦
    Or.inr (@rule48 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies48 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause48 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule49 (X : Type u) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X]
    [TopologyByExample.UniqueSequentialLimitsSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    totallyPathDisconnectedSpace_of_biconnectedSpace_of_uniqueSequentialLimitsSpace
private theorem clause49 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.BiconnectedSpace
    X) ∨ ¬(TopologyByExample.UniqueSequentialLimitsSpace X) ∨
    (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.UniqueSequentialLimitsSpace X)).elim (fun h1 ↦ Or.inr (@rule49 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies49 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause49 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule50 (X : Type u) [TopologicalSpace X] [TopologyByExample.BihomogeneousSpace X]
    [TopologyByExample.AbelianHomeomorphismGroup X] :
    TopologyByExample.TorsionHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.bihomogeneous_abelian_torsion
private theorem clause50 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.BihomogeneousSpace X) ∨ ¬(TopologyByExample.AbelianHomeomorphismGroup X) ∨
    (TopologyByExample.TorsionHomeomorphismGroup X) :=
  (Classical.em (TopologyByExample.BihomogeneousSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AbelianHomeomorphismGroup X)).elim (fun h1 ↦ Or.inr (@rule50 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies50 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨12, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause50 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule51 (X : Type u) [TopologicalSpace X] [TopologyByExample.BihomogeneousSpace X] :
    TopologyByExample.HomogeneousSpace X :=
    TopologyByExample.PolishSpaces.bihomogeneous_homogeneous
private theorem clause51 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.BihomogeneousSpace X) ∨ (TopologyByExample.HomogeneousSpace X) :=
  (Classical.em (TopologyByExample.BihomogeneousSpace X)).elim (fun h0 ↦ Or.inr (@rule51 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies51 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨12, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause51 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule52 (X : Type u) [TopologicalSpace X] [TopologyByExample.CSpace X]
    [PrespectralSpace X] :
    TopologyByExample.BSpace X :=
    TopologyByExample.bSpace_of_cSpace_of_prespectral
private theorem clause52 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CSpace X) ∨
    ¬(PrespectralSpace X) ∨ (TopologyByExample.BSpace X) :=
  (Classical.em (TopologyByExample.CSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PrespectralSpace X)).elim (fun h1 ↦ Or.inr (@rule52 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies52 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨13, of_decide_eq_true rfl⟩,
    false), (⟨20, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause52 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule53 (X : Type u) [TopologicalSpace X] [TopologyByExample.CSpace X]
    [TopologyByExample.DSpace X] :
    TopologyByExample.ScottTopologySpace X :=
    TopologyByExample.scottTopologySpace_of_cSpace_of_dSpace
private theorem clause53 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CSpace X) ∨
    ¬(TopologyByExample.DSpace X) ∨ (TopologyByExample.ScottTopologySpace X) :=
  (Classical.em (TopologyByExample.CSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.DSpace X)).elim (fun h1 ↦ Or.inr (@rule53 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies53 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨13, of_decide_eq_true rfl⟩,
    false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause53 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule54 (X : Type u) [TopologicalSpace X] [TopologyByExample.CSpace X]
    [TopologyByExample.DSpace X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.soberSpace_of_cSpace_of_dSpace
private theorem clause54 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CSpace X) ∨
    ¬(TopologyByExample.DSpace X) ∨ (TopologyByExample.SoberSpace X) :=
  (Classical.em (TopologyByExample.CSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.DSpace X)).elim (fun h1 ↦ Or.inr (@rule54 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies54 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨13, of_decide_eq_true rfl⟩,
    false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause54 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule55 (X : Type u) [TopologicalSpace X] [TopologyByExample.CSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.locallyCompactSpace_of_cSpace
private theorem clause55 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.CSpace X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.CSpace X)).elim (fun h0 ↦ Or.inr (@rule55 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies55 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨13, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause55 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule56 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X ≤ Cardinal.continuum) :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.cardinalityAtMostContinuum_le_two_to_c h1
private theorem clause56 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X ≤ Cardinal.continuum)
    ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X ≤ Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule56 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies56 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨15, of_decide_eq_true rfl⟩,
    false), (⟨14, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause56 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule57 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X ≤ Cardinal.continuum)
    (h2 : ¬(Cardinal.mk X < Cardinal.continuum)) :
    Cardinal.mk X = Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.cardinalityContinuum_of_le_of_not_lt h1 h2
private theorem clause57 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X ≤ Cardinal.continuum)
    ∨ (Cardinal.mk X < Cardinal.continuum) ∨ (Cardinal.mk X = Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X ≤ Cardinal.continuum)).elim (fun h0 ↦ Or.inr ((Classical.em
    (Cardinal.mk X < Cardinal.continuum)).elim Or.inl (fun h1 ↦ Or.inr (@rule57 X ‹TopologicalSpace
    X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies57 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨15, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, true), (⟨16, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause57 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule58 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X = Cardinal.continuum) :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.cardinalityContinuum_atMost h1
private theorem clause58 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X = Cardinal.continuum)
    ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X = Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule58 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies58 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨16, of_decide_eq_true rfl⟩,
    false), (⟨14, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause58 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule59 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X = Cardinal.continuum) :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.cardinalityContinuum_le h1
private theorem clause59 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X = Cardinal.continuum)
    ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X = Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule59 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies59 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨16, of_decide_eq_true rfl⟩,
    false), (⟨15, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause59 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule60 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X = Cardinal.continuum) :
    ¬(Cardinal.mk X < Cardinal.continuum) :=
    TopologyByExample.cardinalityContinuum_not_less h1
private theorem clause60 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X = Cardinal.continuum)
    ∨ ¬(Cardinal.mk X < Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X = Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule60 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies60 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨16, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause60 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule61 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X < Cardinal.continuum) :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.cardinalityLessThanContinuum_atMost h1
private theorem clause61 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X < Cardinal.continuum)
    ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X < Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule61 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies61 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨17, of_decide_eq_true rfl⟩,
    false), (⟨14, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause61 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule62 (X : Type u) [TopologicalSpace X] (h1 : Cardinal.mk X < Cardinal.continuum) :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.cardinalityLessThanContinuum_le h1
private theorem clause62 (X : Type u) [TopologicalSpace X] : ¬(Cardinal.mk X < Cardinal.continuum)
    ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (Cardinal.mk X < Cardinal.continuum)).elim (fun h0 ↦ Or.inr (@rule62 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies62 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨17, of_decide_eq_true rfl⟩,
    false), (⟨15, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause62 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule63 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.CountableDenseHomogeneousSpace X] [TopologyByExample.RigidSpace X]
    [TopologicalSpace.SeparableSpace X] :
    Subsingleton X :=
    TopologyByExample.cdh_rigid_separable_subsingleton
private theorem clause63 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ ¬(TopologyByExample.RigidSpace X) ∨
    ¬(TopologicalSpace.SeparableSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologyByExample.RigidSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h2 ↦ Or.inr (@rule63 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies63 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨33, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause63 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule64 (X : Type u) [TopologicalSpace X] (h1 : ∃ s : Set X, IsClosed s ∧
    IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :
    ¬(∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) :=
    TopologyByExample.not_countableExtent_of_exists_closed_discrete_continuum_le h1
private theorem clause64 (X : Type u) [TopologicalSpace X] : ¬(∃ s : Set X, IsClosed s ∧
    IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) ∨ ¬(∀ s : Set X, ¬ s.Countable → ∃ x, AccPt
    x (𝓟 s)) :=
  (Classical.em (∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s)).elim
    (fun h0 ↦ Or.inr (@rule64 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies64 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨18, of_decide_eq_true rfl⟩,
    false), (⟨35, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause64 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule65 (X : Type u) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_scatteredSpace
private theorem clause65 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (PreconnectedSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr
    (@rule65 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies65 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause65 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule66 (X : Type u) [TopologicalSpace X] [CompactSpace X] [Countable X] :
    SeqCompactSpace X :=
    TopologyByExample.seqCompactSpace_of_compactSpace_of_countable
private theorem clause66 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(Countable X) ∨
    (SeqCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Countable X)).elim (fun h1
    ↦ Or.inr (@rule66 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies66 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause66 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule67 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.CountableDenseHomogeneousSpace X]
    :
    TotallyDisconnectedSpace X :=
    TopologyByExample.PolishSpaces.compact_embeddableInRealLine_cdh_totallyDisconnected
private theorem clause67 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (TotallyDisconnectedSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule67 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies67 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause67 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule68 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.CountableDenseHomogeneousSpace X]
    :
    ZeroDimensionalSpace X :=
    TopologyByExample.PolishSpaces.compact_embeddableInRealLine_cdh_zeroDimensional
private theorem clause68 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule68 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies68 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause68 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule69 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.EmbeddableInRealLine X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.PolishSpaces.compact_embeddableInRealLine_linearlyOrderable
private theorem clause69 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (∃ o : LinearOrder X, @OrderTopology X _
    o.toPreorder) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.EmbeddableInRealLine X)).elim (fun h1 ↦ Or.inr (@rule69 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies69 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause69 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule70 (X : Type u) [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology
    X] [T1Space X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.OpenProblemTheorems.gryzlov_compact_firstCountable_t1_card_le_continuum
private theorem clause70 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(FirstCountableTopology X) ∨ ¬(T1Space X) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (FirstCountableTopology
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦ Or.inr (@rule70 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies70 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause70 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule71 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TopologyByExample.RealcompactSpace X :=
    TopologyByExample.RealcompactSpace.of_compactSpace
private theorem clause71 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    (TopologyByExample.RealcompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr (@rule71 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies71 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause71 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule72 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    CountablyCompactSpace X :=
    inferInstance
private theorem clause72 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr (@rule72 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies72 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause72 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule73 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    TopologyByExample.LocallyRelativelyCompactSpace X :=
    inferInstance
private theorem clause73 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    (TopologyByExample.LocallyRelativelyCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr (@rule73 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies73 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨88, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause73 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule74 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ParacompactSpace X :=
    TopologyByExample.paracompactSpace_of_compactSpace
private theorem clause74 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ (ParacompactSpace
    X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr (@rule74 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies74 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause74 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule75 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    SigmaCompactSpace X :=
    inferInstance
private theorem clause75 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    (SigmaCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr (@rule75 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies75 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause75 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule76 (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    WeaklyLocallyCompactSpace X :=
    inferInstance
private theorem clause76 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    (WeaklyLocallyCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr (@rule76 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies76 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause76 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule77 (X : Type u) [TopologicalSpace X] [CompactSpace X] (h2 : ∃ o : LinearOrder
    X, @OrderTopology X _ o.toPreorder) [FirstCountableTopology X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
    CompactHausdorff.compact_linearlyOrderable_firstCountable_hereditarilyParacompact
      h2
private theorem clause77 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) ∨ ¬(FirstCountableTopology X) ∨
    (TopologyByExample.HereditarilyParacompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr ((Classical.em (FirstCountableTopology
    X)).elim (fun h2 ↦ Or.inr (@rule77 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies77 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨74,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause77 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule78 (X : Type u) [TopologicalSpace X] [CompactSpace X] (h2 : ∃ o : LinearOrder
    X, @OrderTopology X _ o.toPreorder) [TopologyByExample.HereditarilyParacompactSpace X] :
    FirstCountableTopology X :=
    CompactHausdorff.compact_linearlyOrderable_hereditarilyParacompact_firstCountable
      h2
private theorem clause78 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) ∨
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ (FirstCountableTopology X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h2 ↦ Or.inr (@rule78 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies78 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause78 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule79 (X : Type u) [TopologicalSpace X] [CompactSpace X] (h2 : ∃ o : LinearOrder
    X, @OrderTopology X _ o.toPreorder) [Nonempty X] :
    ∃ o : CompleteLinearOrder X, letI := o; OrderTopology X :=
    TopologyByExample.exists_completeLinearOrder_of_compactSpace h2
private theorem clause79 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) ∨ (∃ o : CompleteLinearOrder X, letI := o;
    OrderTopology X) ∨ ¬(Nonempty X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr ((Classical.em (∃ o :
    CompleteLinearOrder X, letI := o; OrderTopology X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em
    (Nonempty X)).elim (fun h3 ↦ False.elim (h2 (@rule79 X ‹TopologicalSpace X› h0 h1 h3))) id))))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies79 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨23, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_false (P := proposition X)) h)) h)) (clause79 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule80 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.DyadicSpace X :=
    TopologyByExample.CompactHausdorff.compact_metrizable_dyadic
private theorem clause80 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologicalSpace.MetrizableSpace X) ∨ (TopologyByExample.DyadicSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.MetrizableSpace X)).elim (fun h1 ↦ Or.inr (@rule80 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies80 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause80 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule81 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.EberleinCompactSpace X :=
    TopologyByExample.CompactHausdorff.compact_metrizable_eberleinCompact
private theorem clause81 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologicalSpace.MetrizableSpace X) ∨ (TopologyByExample.EberleinCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.MetrizableSpace X)).elim (fun h1 ↦ Or.inr (@rule81 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies81 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause81 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule82 (X : Type u) [TopologicalSpace X] [CompactSpace X] [NormalSpace X]
    [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_normalSpace_of_biconnectedSpace
private theorem clause82 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(NormalSpace X)
    ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h2 ↦ Or.inr
    (@rule82 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies82 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause82 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule83 (X : Type u) [TopologicalSpace X] [PrespectralSpace X] :
    LocallyCompactSpace X :=
    inferInstance
private theorem clause83 (X : Type u) [TopologicalSpace X] : ¬(PrespectralSpace X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (PrespectralSpace X)).elim (fun h0 ↦ Or.inr (@rule83 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies83 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨20, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause83 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule84 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.PunctiformSpace X] :
    TotallyDisconnectedSpace X :=
    TopologyByExample.compact_punctiform_totallyDisconnected
private theorem clause84 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.PunctiformSpace X) ∨ (TotallyDisconnectedSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PunctiformSpace X)).elim (fun h1 ↦ Or.inr (@rule84 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies84 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause84 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule85 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.ScatteredSpace X] :
    SeqCompactSpace X :=
    TopologyByExample.OpenProblemTheorems.seqCompactSpace_of_compact_scattered
private theorem clause85 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (SeqCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule85 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies85 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause85 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule86 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T0Space X] [Nonempty X] :
    TopologyByExample.HasClosedPoint X :=
    TopologyByExample.hasClosedPoint_of_compactSpace_t0Space
private theorem clause86 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T0Space X) ∨
    (TopologyByExample.HasClosedPoint X) ∨ ¬(Nonempty X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HasClosedPoint X)).elim Or.inl (fun h2 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h3 ↦ False.elim (h2 (@rule86 X ‹TopologicalSpace X› h0
    h1 h3))) id)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies86 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_false (P := proposition X)) h)) h)) (clause86 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule87 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace
private theorem clause87 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h2 ↦ Or.inr (@rule87 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies87 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause87 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule88 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (h3 :
    Cardinal.mk X ≤ Cardinal.continuum) :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.compact_t2_cardinalityAtMostContinuum_weight h3
private theorem clause88 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(Cardinal.mk X ≤ Cardinal.continuum) ∨ (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (Cardinal.mk X ≤ Cardinal.continuum)).elim (fun h2 ↦ Or.inr (@rule88 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies88 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, false), (⟨144,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause88 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule89 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (h3 : ∀ S :
    Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) (h4 :
    ¬(TopologyByExample.ContainsBetaNat X)) :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.compact_t2_ccc_not_containsBetaNat_weightAtMostContinuum h3
      h4
private theorem clause89 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨
    (TopologyByExample.ContainsBetaNat X) ∨ (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint
    id → S.Countable)).elim (fun h2 ↦ Or.inr ((Classical.em (TopologyByExample.ContainsBetaNat
    X)).elim Or.inl (fun h3 ↦ Or.inr (@rule89 X ‹TopologicalSpace X› h0 h1 h2 h3)))) Or.inl))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies89 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨28,
    of_decide_eq_true rfl⟩, true), (⟨144, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) h)) h)) h)) (clause89 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule90 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CompletelyNormalSpace X] [SequentialSpace X] :
    FrechetUrysohnSpace X :=
    TopologyByExample.CompactHausdorff.compact_t2_completelyNormal_sequential_frechetUrysohn
private theorem clause90 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(CompletelyNormalSpace X) ∨ ¬(SequentialSpace X) ∨ (FrechetUrysohnSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (CompletelyNormalSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (SequentialSpace X)).elim (fun h3 ↦ Or.inr (@rule90 X ‹TopologicalSpace X› h0 h1 h2 h3))
    Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies90 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨114,
    of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause90 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule91 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Countable
    X] :
    TopologyByExample.ScatteredSpace X :=
    TopologyByExample.CompactHausdorff.compact_t2_countable_scattered
private theorem clause91 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(Countable X) ∨ (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (Countable X)).elim (fun h2 ↦ Or.inr (@rule91 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies91 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause91 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule92 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.CountablyTightSpace X] (h4 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.compact_t2_countablyTight_ccc_weightAtMostContinuum h4
private theorem clause92 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.CountablyTightSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧
    s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ (TopologyByExample.WeightAtMostContinuum
    X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.CountablyTightSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h3 ↦ Or.inr (@rule92 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies92 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause92 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule93 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [FrechetUrysohnSpace X] (h4 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.compact_t2_frechetUrysohn_ccc_cardAtMostContinuum h4
private theorem clause93 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(FrechetUrysohnSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (FrechetUrysohnSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (∀ S : Set
    (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim (fun h3
    ↦ Or.inr (@rule93 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies93 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause93 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule94 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.HereditarilyParacompactSpace X] :
    FrechetUrysohnSpace X :=
    TopologyByExample.CompactHausdorff.compact_t2_hereditarilyParacompact_frechetUrysohn
private theorem clause94 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ (FrechetUrysohnSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h2 ↦ Or.inr
    (@rule94 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies94 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨62,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause94 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule95 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.HereditarilyParacompactSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.EberleinCompactSpace X :=
    TopologyByExample.CompactHausdorff.compact_t2_hereditarilyParacompact_scattered_eberlein
private theorem clause95 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.HereditarilyParacompactSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.EberleinCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HereditarilyParacompactSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h3 ↦ Or.inr (@rule95 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies95 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause95 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule96 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.HomogeneousSpace X] [TopologyByExample.CountableHomeomorphismGroup X] :
    Finite X :=
    TopologyByExample.HomeoGroups.compact_t2_homogeneous_countableHomeo_finite
private theorem clause96 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.HomogeneousSpace X) ∨ ¬(TopologyByExample.CountableHomeomorphismGroup X) ∨
    (Finite X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (TopologyByExample.CountableHomeomorphismGroup X)).elim (fun h3 ↦ Or.inr
    (@rule96 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies96 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨36,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause96 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule97 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.HomeoGroups.compact_t2_compactOpenHomeoGroup
private theorem clause97 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr (@rule97 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies97 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause97 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule98 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    NormalSpace X :=
    inferInstance
private theorem clause98 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    (NormalSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr (@rule98 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies98 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause98 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule99 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace.MetrizableSpace X] [ZeroDimensionalSpace X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.CompactHausdorff.compact_t2_metrizable_zeroDimensional_linearlyOrderable
private theorem clause99 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologicalSpace.MetrizableSpace X) ∨ ¬(ZeroDimensionalSpace X) ∨ (∃ o : LinearOrder X,
    @OrderTopology X _ o.toPreorder) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (ZeroDimensionalSpace X)).elim (fun h3 ↦ Or.inr (@rule99 X ‹TopologicalSpace X›
    h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies99 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause99 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule100 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.RadialSpace X] (h4 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.compact_t2_radial_ccc_cardAtMostContinuum h4
private theorem clause100 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.RadialSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.RadialSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim (fun h3 ↦ Or.inr (@rule100 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies100 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause100 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule101 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.ScatteredSpace X] [FirstCountableTopology X] :
    Countable X :=
    TopologyByExample.CompactHausdorff.compact_t2_scattered_firstCountable_countable
private theorem clause101 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ ¬(FirstCountableTopology X) ∨ (Countable X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (FirstCountableTopology X)).elim (fun h3 ↦ Or.inr (@rule101 X ‹TopologicalSpace
    X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies101 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause101 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule102 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologyByExample.ScatteredSpace X] :
    SeqCompactSpace X :=
    TopologyByExample.CompactHausdorff.compact_t2_scattered_seqCompact
private theorem clause102 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (SeqCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr (@rule102 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies102 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨115,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause102 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule103 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SeqCompactSpace X] (h4 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.compact_t2_seqCompact_ccc_weightAtMostContinuum h4
private theorem clause103 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨ ¬(T2Space X) ∨
    ¬(SeqCompactSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SeqCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (∀ S : Set (Set
    X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim (fun h3 ↦
    Or.inr (@rule103 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies103 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause103 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule104 (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [TopologyByExample.UltraconnectedSpace X] :
    SeqCompactSpace X :=
    TopologyByExample.seqCompactSpace_of_compactSpace_of_ultraconnectedSpace
private theorem clause104 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(TopologyByExample.UltraconnectedSpace X) ∨ (SeqCompactSpace X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.UltraconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule104 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies104 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨138, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause104 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule105 (X : Type u) [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace
    X] [SecondCountableTopology X] [T1Space X] (h5 : ¬(TopologyByExample.HasIsolatedPoint X))
    [Nonempty X] :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
    compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_countableDenseHomogeneous
      h5
private theorem clause105 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.CountableDenseHomogeneousSpace X) ∨
    ¬(Nonempty X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h4 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim Or.inl (fun h5 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h6 ↦ False.elim (h5 (@rule105 X ‹TopologicalSpace X› h0
    h1 h2 h3 h4 h6))) id)))))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies105 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h)) h)) h)) (clause105
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule106 (X : Type u) [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace
    X] [SecondCountableTopology X] [T1Space X] (h5 : ¬(TopologyByExample.HasIsolatedPoint X))
    [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
    compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_admitsTopologicalGroupStructure
      h5
private theorem clause106 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.AdmitsTopologicalGroupStructure X)
    ∨ ¬(Nonempty X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h4 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsTopologicalGroupStructure X)).elim Or.inl (fun h5 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h6 ↦ False.elim (h5 (@rule106 X ‹TopologicalSpace X› h0
    h1 h2 h3 h4 h6))) id)))))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies106 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X)
    (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h)) h)) h)) (clause106
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule107 (X : Type u) [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace
    X] [SecondCountableTopology X] [T1Space X] (h5 : ¬(TopologyByExample.HasIsolatedPoint X))
    [TopologyByExample.RigidSpace X] :
    DiscreteTopology X :=
    PolishSpaces.compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_rigid_discrete
      h5
private theorem clause107 (X : Type u) [TopologicalSpace X] : ¬(CompactSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨
    (TopologyByExample.HasIsolatedPoint X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (DiscreteTopology
    X) :=
  (Classical.em (CompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (T1Space X)).elim (fun h3 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h4 ↦ Or.inr ((Classical.em
    (TopologyByExample.RigidSpace X)).elim (fun h5 ↦ Or.inr (@rule107 X ‹TopologicalSpace X› h0 h1
    h2 h3 h4 h5)) Or.inl)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies107 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true
    rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X)
    (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) h)) h)) h)) h)) (clause107
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule108 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : CompleteLinearOrder X, letI
    := o; OrderTopology X) :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_exists_completeLinearOrder h1
private theorem clause108 (X : Type u) [TopologicalSpace X] : ¬(∃ o : CompleteLinearOrder X, letI
    := o; OrderTopology X) ∨ (CompactSpace X) :=
  (Classical.em (∃ o : CompleteLinearOrder X, letI := o; OrderTopology X)).elim (fun h0 ↦ Or.inr
    (@rule108 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies108 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨23, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause108 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule109 (X : Type u) [TopologicalSpace X] (h1 : ∃ o : CompleteLinearOrder X, letI
    := o; OrderTopology X) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.exists_linearOrder_of_exists_completeLinearOrder h1
private theorem clause109 (X : Type u) [TopologicalSpace X] : ¬(∃ o : CompleteLinearOrder X, letI
    := o; OrderTopology X) ∨ (∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (∃ o : CompleteLinearOrder X, letI := o; OrderTopology X)).elim (fun h0 ↦ Or.inr
    (@rule109 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies109 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨23, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause109 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule110 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [Countable X] :
    TopologyByExample.ScatteredSpace X :=
    TopologyByExample.PolishSpaces.completelyMetrizable_countable_scattered
private theorem clause110 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(Countable X) ∨
    (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (Countable X)).elim (fun h1 ↦ Or.inr (@rule110 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies110 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause110 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule111 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    BaireSpace X :=
    TopologyByExample.baireSpace_of_isCompletelyMetrizableSpace
private theorem clause111 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ (BaireSpace X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule111 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies111 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause111 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule112 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.metrizableSpace_of_isCompletelyMetrizableSpace
private theorem clause112 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr (@rule112 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies112 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause112 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule113 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected
private theorem clause113 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(LocallyConnectedSpace X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule113 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies113 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause113 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule114 (X : Type u) [TopologicalSpace X] [CompletelyNormalSpace X]
    [PreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    stronglyConnectedSpace_of_completelyNormalSpace_preconnectedSpace_scatteredSpace
private theorem clause114 (X : Type u) [TopologicalSpace X] : ¬(CompletelyNormalSpace X) ∨
    ¬(PreconnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (CompletelyNormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (PreconnectedSpace
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦
    Or.inr (@rule114 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies114 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨25, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause114 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule115 (X : Type u) [TopologicalSpace X] [CompletelyNormalSpace X] :
    NormalSpace X :=
    inferInstance
private theorem clause115 (X : Type u) [TopologicalSpace X] : ¬(CompletelyNormalSpace X) ∨
    (NormalSpace X) :=
  (Classical.em (CompletelyNormalSpace X)).elim (fun h0 ↦ Or.inr (@rule115 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies115 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨25, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause115 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule116 (X : Type u) [TopologicalSpace X] [CompletelyNormalSpace X]
    [LocallyConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    LocallyPathConnectedSpace X :=
    TopologyByExample.locallyPathConnectedSpace_of_completelyNormal_locallyConnected_scattered
private theorem clause116 (X : Type u) [TopologicalSpace X] : ¬(CompletelyNormalSpace X) ∨
    ¬(LocallyConnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (LocallyPathConnectedSpace
    X) :=
  (Classical.em (CompletelyNormalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr (@rule116 X ‹TopologicalSpace X› h0
    h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies116 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨25, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨87,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause116 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule117 (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X]
    [TopologyByExample.FSpace X] (h3 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) :
    ExtremallyDisconnected X :=
    TopologyByExample.CompactHausdorff.completelyRegular_fSpace_ccc_extremallyDisconnected h3
private theorem clause117 (X : Type u) [TopologicalSpace X] : ¬(CompletelyRegularSpace X) ∨
    ¬(TopologyByExample.FSpace X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
    S.PairwiseDisjoint id → S.Countable) ∨ (ExtremallyDisconnected X) :=
  (Classical.em (CompletelyRegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (∀ S : Set (Set X), (∀ s ∈
    S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim (fun h2 ↦ Or.inr
    (@rule117 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies117 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    false), (⟨51, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨50,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause117 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule118 (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X] :
    RegularSpace X :=
    inferInstance
private theorem clause118 (X : Type u) [TopologicalSpace X] : ¬(CompletelyRegularSpace X) ∨
    (RegularSpace X) :=
  (Classical.em (CompletelyRegularSpace X)).elim (fun h0 ↦ Or.inr (@rule118 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies118 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause118 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule119 (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X] [T0Space X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
    inferInstance
private theorem clause119 (X : Type u) [TopologicalSpace X] : ¬(CompletelyRegularSpace X) ∨
    ¬(T0Space X) ∨ (TopologyByExample.FunctionallyHausdorffSpace X) :=
  (Classical.em (CompletelyRegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr (@rule119 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies119 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause119 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule120 (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X] [T0Space X]
    [LindelofSpace X] :
    TopologyByExample.RealcompactSpace X :=
    TopologyByExample.realcompactSpace_of_lindelofSpace
private theorem clause120 (X : Type u) [TopologicalSpace X] : ¬(CompletelyRegularSpace X) ∨
    ¬(T0Space X) ∨ ¬(LindelofSpace X) ∨ (TopologyByExample.RealcompactSpace X) :=
  (Classical.em (CompletelyRegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (LindelofSpace X)).elim (fun h2 ↦ Or.inr (@rule120 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies120 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨105,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause120 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule121 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [CompactSpace X]
    [TopologyByExample.HomogeneousSpace X] [TopologyByExample.EmbeddableInRealLine X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.connected_compact_homogeneous_embeddableInRealLine_subsingleton
private theorem clause121 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(CompactSpace X) ∨ ¬(TopologyByExample.HomogeneousSpace X) ∨
    ¬(TopologyByExample.EmbeddableInRealLine X) ∨ (Subsingleton X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.HomogeneousSpace X)).elim (fun h2 ↦ Or.inr
    ((Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h3 ↦ Or.inr (@rule121 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies121 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause121 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule122 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [CompactSpace X]
    [TopologyByExample.EmbeddableInRealLine X] [Nonempty X] :
    TopologyByExample.FixedPointProperty X :=
    PolishSpaces.connected_compact_nonempty_embeddableInRealLine_fixedPointProperty
private theorem clause122 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(CompactSpace X) ∨ ¬(TopologyByExample.EmbeddableInRealLine X) ∨
    (TopologyByExample.FixedPointProperty X) ∨ ¬(Nonempty X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CompactSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.EmbeddableInRealLine X)).elim (fun h2 ↦
    Or.inr ((Classical.em (TopologyByExample.FixedPointProperty X)).elim Or.inl (fun h3 ↦ Or.inr
    ((Classical.em (Nonempty X)).elim (fun h4 ↦ False.elim (h3 (@rule122 X ‹TopologicalSpace X› h0
    h1 h2 h4))) id)))) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies122 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨61,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause122 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule123 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [Countable X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_preconnectedSpace_of_countable
private theorem clause123 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨ ¬(Countable
    X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Countable X)).elim
    (fun h1 ↦ Or.inr (@rule123 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies123 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause123 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule124 (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] [DiscreteTopology
    X] [TopologyByExample.HasIsolatedPoint X] :
    ContractibleSpace X :=
    TopologyByExample.PolishSpaces.connected_discrete_isolated_contractible
private theorem clause124 (X : Type u) [TopologicalSpace X] : ¬(PreconnectedSpace X) ∨
    ¬(DiscreteTopology X) ∨ ¬(TopologyByExample.HasIsolatedPoint X) ∨ (ContractibleSpace X) :=
  (Classical.em (PreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (DiscreteTopology
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.HasIsolatedPoint X)).elim (fun h2 ↦
    Or.inr (@rule124 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies124 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause124 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
