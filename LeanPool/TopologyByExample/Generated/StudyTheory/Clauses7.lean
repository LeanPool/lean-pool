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

private theorem rule750 (X : Type u) [TopologicalSpace X] [T25Space X] :
    T2Space X :=
    inferInstance
private theorem clause750 (X : Type u) [TopologicalSpace X] : ¬(T25Space X) ∨ (T2Space X) :=
  (Classical.em (T25Space X)).elim (fun h0 ↦ Or.inr (@rule750 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies750 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨141, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause750 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule751 (X : Type u) [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [PerfectlyNormalSpace X] :
    FirstCountableTopology X :=
    TopologyByExample.firstCountableTopology_of_weaklyLocallyCompactSpace_of_perfectlyNormalSpace
private theorem clause751 (X : Type u) [TopologicalSpace X] : ¬(WeaklyLocallyCompactSpace X) ∨
    ¬(PerfectlyNormalSpace X) ∨ (FirstCountableTopology X) :=
  (Classical.em (WeaklyLocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PerfectlyNormalSpace X)).elim (fun h1 ↦ Or.inr (@rule751 X ‹TopologicalSpace X› h0 h1))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies751 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨143, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause751 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule752 (X : Type u) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space
    X] [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_weaklyLocallyCompactSpace_of_t2Space_of_biconnectedSpace
private theorem clause752 (X : Type u) [TopologicalSpace X] : ¬(WeaklyLocallyCompactSpace X) ∨
    ¬(T2Space X) ∨ ¬(TopologyByExample.BiconnectedSpace X) ∨ (Subsingleton X) :=
  (Classical.em (WeaklyLocallyCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.BiconnectedSpace X)).elim (fun h2 ↦
    Or.inr (@rule752 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies752 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨143, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause752 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule753 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.WeightAtMostContinuum X] :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.weightAtMostContinuum_t0_cardinalityAtMostTwoToContinuum
private theorem clause753 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.WeightAtMostContinuum X) ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WeightAtMostContinuum X)).elim (fun h1 ↦ Or.inr (@rule753 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies753 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause753 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule754 (X : Type u) [TopologicalSpace X] [TopologyByExample.WellFilteredSpace X]
    [TopologyByExample.CoreCompactSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.locallyCompactSpace_of_wellFiltered_of_coreCompact
private theorem clause754 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(TopologyByExample.CoreCompactSpace X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (TopologyByExample.WellFilteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CoreCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule754 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies754 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨145, of_decide_eq_true rfl⟩,
    false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause754 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule755 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.WellFilteredSpace X] [TopologyByExample.CoreCompactSpace X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.soberSpace_of_wellFiltered_of_coreCompact
private theorem clause755 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(TopologyByExample.CoreCompactSpace X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CoreCompactSpace X)).elim (fun h2 ↦ Or.inr (@rule755 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies755 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨121,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause755 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule756 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.WellFilteredSpace X] [LocallyCompactSpace X] :
    TopologyByExample.SoberSpace X :=
    TopologyByExample.soberSpace_of_wellFiltered_of_locallyCompact
private theorem clause756 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ ¬(LocallyCompactSpace X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim (fun h2 ↦ Or.inr (@rule756 X ‹TopologicalSpace X› h0 h1 h2))
    Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies756 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨121,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause756 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule757 (X : Type u) [TopologicalSpace X] [T0Space X]
    [TopologyByExample.WellFilteredSpace X] :
    TopologyByExample.DSpace X :=
    TopologyByExample.dSpace_of_wellFilteredSpace
private theorem clause757 (X : Type u) [TopologicalSpace X] : ¬(T0Space X) ∨
    ¬(TopologyByExample.WellFilteredSpace X) ∨ (TopologyByExample.DSpace X) :=
  (Classical.em (T0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WellFilteredSpace X)).elim (fun h1 ↦ Or.inr (@rule757 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies757 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause757 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule758 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    [TopologyByExample.RigidSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.zeroDimensional_polish_rigid_discrete
private theorem clause758 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(SecondCountableTopology X) ∨
    ¬(TopologyByExample.RigidSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr ((Classical.em (TopologyByExample.RigidSpace
    X)).elim (fun h3 ↦ Or.inr (@rule758 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl))
    Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies758 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨24, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨107,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause758 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule759 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] :
    CompletelyRegularSpace X :=
    inferInstance
private theorem clause759 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    (CompletelyRegularSpace X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr (@rule759 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies759 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause759 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule760 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] :
    TopologyByExample.CountableDimensionalSpace X :=
    TopologyByExample.PolishSpaces.zeroDimensional_countableDimensional
private theorem clause760 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    (TopologyByExample.CountableDimensionalSpace X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr (@rule760 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies760 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨34, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause760 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule761 (X : Type u) [TopologicalSpace X] [LindelofSpace X] [ZeroDimensionalSpace
    X] :
    TopologyByExample.DimAtMostOneSpace X :=
    TopologyByExample.PolishSpaces.zeroDimensional_lindelof_dimAtMostOne
private theorem clause761 (X : Type u) [TopologicalSpace X] : ¬(LindelofSpace X) ∨
    ¬(ZeroDimensionalSpace X) ∨ (TopologyByExample.DimAtMostOneSpace X) :=
  (Classical.em (LindelofSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (ZeroDimensionalSpace
    X)).elim (fun h1 ↦ Or.inr (@rule761 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies761 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause761 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule762 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [LocallyCompactSpace X] :
    PrespectralSpace X :=
    TopologyByExample.prespectralSpace_of_zeroDimensional_of_locallyCompact
private theorem clause762 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    ¬(LocallyCompactSpace X) ∨ (PrespectralSpace X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (LocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule762 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies762 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause762 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule763 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T1Space X] :
    TopologyByExample.EmbeddableInRealLine X :=
    TopologyByExample.PolishSpaces.zeroDimensional_secondCountable_t1_embeddableInRealLine
private theorem clause763 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨ (TopologyByExample.EmbeddableInRealLine X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦
    Or.inr (@rule763 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies763 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause763 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule764 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [T1Space X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
    TopologyByExample.PolishSpaces.zeroDimensional_secondCountable_t1_linearlyOrderable
private theorem clause764 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    ¬(SecondCountableTopology X) ∨ ¬(T1Space X) ∨ (∃ o : LinearOrder X, @OrderTopology X _
    o.toPreorder) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (SecondCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦
    Or.inr (@rule764 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies764 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨83,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause764 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule765 (X : Type u) [TopologicalSpace X] [ZeroDimensionalSpace X] [T0Space X] :
    TotallySeparatedSpace X :=
    inferInstance
private theorem clause765 (X : Type u) [TopologicalSpace X] : ¬(ZeroDimensionalSpace X) ∨
    ¬(T0Space X) ∨ (TotallySeparatedSpace X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr (@rule765 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies765 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause765 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule766 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AbelianFundamentalGroupSpace X := by
  have s1 : TopologyByExample.AbelianFundamentalGroupSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.AbelianFundamentalGroupSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_abelianFundamentalGroup :
        TopologyByExample.AbelianFundamentalGroupSpace Empty)
    have v_abelian_fundamental_group : TopologyByExample.AbelianFundamentalGroupSpace Empty := (i_1
      v_subsingleton)
    exact v_abelian_fundamental_group
  have s2 : TopologyByExample.AbelianFundamentalGroupSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.AbelianFundamentalGroupSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_abelianFundamentalGroup :
        TopologyByExample.AbelianFundamentalGroupSpace Unit)
    have v_abelian_fundamental_group : TopologyByExample.AbelianFundamentalGroupSpace Unit := (i_1
      v_subsingleton)
    exact v_abelian_fundamental_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.abelianFundamentalGroupSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.abelianFundamentalGroupSpace_iff h.some).2 s2
private theorem clause766 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AbelianFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule766 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies766 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨0, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause766 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule767 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AbelianHomeomorphismGroup X := by
  have s1 : TopologyByExample.AbelianHomeomorphismGroup Empty := by
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_1 : (TopologyByExample.RigidSpace Empty) → TopologyByExample.AbelianHomeomorphismGroup
      Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_abelianHomeomorphismGroup :
        TopologyByExample.AbelianHomeomorphismGroup Empty)
    have v_abelian_homeomorphism_group : TopologyByExample.AbelianHomeomorphismGroup Empty := (i_1
      v_rigid)
    exact v_abelian_homeomorphism_group
  have s2 : TopologyByExample.AbelianHomeomorphismGroup Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.RigidSpace Unit) → TopologyByExample.AbelianHomeomorphismGroup
      Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_abelianHomeomorphismGroup :
        TopologyByExample.AbelianHomeomorphismGroup Unit)
    have v_abelian_homeomorphism_group : TopologyByExample.AbelianHomeomorphismGroup Unit := (i_1
      v_rigid)
    exact v_abelian_homeomorphism_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.abelianHomeomorphismGroup_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.abelianHomeomorphismGroup_iff h.some).2 s2
private theorem clause767 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AbelianHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule767 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies767 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause767 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule768 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    AlexandrovDiscrete X := by
  have s1 : AlexandrovDiscrete Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → AlexandrovDiscrete
      Empty := by
      intro h1 h2
      exact (TopologyByExample.alexandrovDiscrete_of_locallyConnectedSpace : AlexandrovDiscrete
        Empty)
    have v_alexandrov : AlexandrovDiscrete Empty := (i_3 v_locally_connected v_zero_dimensional)
    exact v_alexandrov
  have s2 : AlexandrovDiscrete Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → AlexandrovDiscrete Unit := by
      intro h1
      exact (Finite.toAlexandrovDiscrete : AlexandrovDiscrete Unit)
    have v_alexandrov : AlexandrovDiscrete Unit := (i_2 v_finite)
    exact v_alexandrov
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.alexandrovDiscrete_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.alexandrovDiscrete_iff h.some).2 s2
private theorem clause768 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (AlexandrovDiscrete X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule768 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies768 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨4, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause768 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule769 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) := by
  have s1 : ¬(TopologyByExample.AlmostDiscreteSpace Empty) := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (TopologyByExample.AlmostDiscreteSpace Empty) → ¬(DiscreteTopology Empty) := by
      intro h1
      exact (TopologyByExample.AlmostDiscreteSpace.not_discreteTopology : ¬(DiscreteTopology Empty))
    have v_almost_discrete : ¬(TopologyByExample.AlmostDiscreteSpace Empty) := fun hj ↦ (i_2 hj)
      v_discrete
    exact v_almost_discrete
  have s2 : ¬(TopologyByExample.AlmostDiscreteSpace Unit) := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (TopologyByExample.AlmostDiscreteSpace Unit) → ¬(DiscreteTopology Unit) := by
      intro h1
      exact (TopologyByExample.AlmostDiscreteSpace.not_discreteTopology : ¬(DiscreteTopology Unit))
    have v_almost_discrete : ¬(TopologyByExample.AlmostDiscreteSpace Unit) := fun hj ↦ (i_2 hj)
      v_discrete
    exact v_almost_discrete
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact fun hx ↦ s1 ((TopologyByExample.Homeomorph.almostDiscreteSpace_iff h.some).1 hx)
  · exact fun hx ↦ s2 ((TopologyByExample.Homeomorph.almostDiscreteSpace_iff h.some).1 hx)
private theorem clause769 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.AlmostDiscreteSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule769 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies769 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨5, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause769 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule770 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AnticompactSpace X := by
  have s1 : TopologyByExample.AnticompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.PSpace Empty := by
      intro h1
      exact (TopologyByExample.DiscreteTopology.pSpace : TopologyByExample.PSpace Empty)
    have v_p_space : TopologyByExample.PSpace Empty := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_3 v_cw_complex)
    have i_4 : (T2Space Empty) → T1Space Empty := by
      intro h1
      exact (inferInstance : T1Space Empty)
    have v_t1 : T1Space Empty := (i_4 v_t2)
    have i_5 : (TopologyByExample.PSpace Empty) → (T1Space Empty) →
      TopologyByExample.AnticompactSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.anticompactSpace_of_pSpace_of_t1Space :
        TopologyByExample.AnticompactSpace Empty)
    have v_anticompact : TopologyByExample.AnticompactSpace Empty := (i_5 v_p_space v_t1)
    exact v_anticompact
  have s2 : TopologyByExample.AnticompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.PSpace Unit := by
      intro h1
      exact (TopologyByExample.DiscreteTopology.pSpace : TopologyByExample.PSpace Unit)
    have v_p_space : TopologyByExample.PSpace Unit := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_3 v_cw_complex)
    have i_4 : (T2Space Unit) → T1Space Unit := by
      intro h1
      exact (inferInstance : T1Space Unit)
    have v_t1 : T1Space Unit := (i_4 v_t2)
    have i_5 : (TopologyByExample.PSpace Unit) → (T1Space Unit) →
      TopologyByExample.AnticompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.anticompactSpace_of_pSpace_of_t1Space :
        TopologyByExample.AnticompactSpace Unit)
    have v_anticompact : TopologyByExample.AnticompactSpace Unit := (i_5 v_p_space v_t1)
    exact v_anticompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.anticompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.anticompactSpace_iff h.some).2 s2
private theorem clause770 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AnticompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule770 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies770 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨6, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause770 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule771 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.ArcConnectedSpace X := by
  have s1 : TopologyByExample.ArcConnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.ArcConnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.ArcConnectedSpace Empty)
    have v_arc_connected : TopologyByExample.ArcConnectedSpace Empty := (i_1 v_subsingleton)
    exact v_arc_connected
  have s2 : TopologyByExample.ArcConnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.ArcConnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.ArcConnectedSpace Unit)
    have v_arc_connected : TopologyByExample.ArcConnectedSpace Unit := (i_1 v_subsingleton)
    exact v_arc_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.arcConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.arcConnectedSpace_iff h.some).2 s2
private theorem clause771 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule771 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies771 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause771 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule772 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AsphericalSpace X := by
  have s1 : TopologyByExample.AsphericalSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.AsphericalSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_aspherical :
        TopologyByExample.AsphericalSpace Empty)
    have v_aspherical : TopologyByExample.AsphericalSpace Empty := (i_1 v_subsingleton)
    exact v_aspherical
  have s2 : TopologyByExample.AsphericalSpace Unit := by
    have v_contractible : ContractibleSpace Unit := TopologyByExample.PolishSpaces.unit_contractible
    have i_1 : (ContractibleSpace Unit) → TopologyByExample.AsphericalSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.contractible_aspherical :
        TopologyByExample.AsphericalSpace Unit)
    have v_aspherical : TopologyByExample.AsphericalSpace Unit := (i_1 v_contractible)
    exact v_aspherical
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.asphericalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.asphericalSpace_iff h.some).2 s2
private theorem clause772 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.AsphericalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule772 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies772 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨8, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause772 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule773 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.BSpace X := by
  have s1 : TopologyByExample.BSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → AlexandrovDiscrete
      Empty := by
      intro h1 h2
      exact (TopologyByExample.alexandrovDiscrete_of_locallyConnectedSpace : AlexandrovDiscrete
        Empty)
    have v_alexandrov : AlexandrovDiscrete Empty := (i_3 v_locally_connected v_zero_dimensional)
    have i_4 : (AlexandrovDiscrete Empty) → TopologyByExample.BSpace Empty := by
      intro h1
      exact (TopologyByExample.bSpace_of_alexandrovDiscrete : TopologyByExample.BSpace Empty)
    have v_b_space : TopologyByExample.BSpace Empty := (i_4 v_alexandrov)
    exact v_b_space
  have s2 : TopologyByExample.BSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → AlexandrovDiscrete Unit := by
      intro h1
      exact (Finite.toAlexandrovDiscrete : AlexandrovDiscrete Unit)
    have v_alexandrov : AlexandrovDiscrete Unit := (i_2 v_finite)
    have i_3 : (AlexandrovDiscrete Unit) → TopologyByExample.BSpace Unit := by
      intro h1
      exact (TopologyByExample.bSpace_of_alexandrovDiscrete : TopologyByExample.BSpace Unit)
    have v_b_space : TopologyByExample.BSpace Unit := (i_3 v_alexandrov)
    exact v_b_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.bSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.bSpace_iff h.some).2 s2
private theorem clause773 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.BSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule773 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies773 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨9, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause773 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule774 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    BaireSpace X := by
  have s1 : BaireSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologicalSpace.IsCompletelyMetrizableSpace Empty := by
      intro h1
      exact (TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology :
        TopologicalSpace.IsCompletelyMetrizableSpace Empty)
    have v_completely_metrizable : TopologicalSpace.IsCompletelyMetrizableSpace Empty := (i_2
      v_discrete)
    have i_3 : (TopologicalSpace.IsCompletelyMetrizableSpace Empty) → BaireSpace Empty := by
      intro h1
      exact (TopologyByExample.baireSpace_of_isCompletelyMetrizableSpace : BaireSpace Empty)
    have v_baire : BaireSpace Empty := (i_3 v_completely_metrizable)
    exact v_baire
  have s2 : BaireSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.IsCompletelyMetrizableSpace Unit := by
      intro h1
      exact (TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology :
        TopologicalSpace.IsCompletelyMetrizableSpace Unit)
    have v_completely_metrizable : TopologicalSpace.IsCompletelyMetrizableSpace Unit := (i_2
      v_discrete)
    have i_3 : (TopologicalSpace.IsCompletelyMetrizableSpace Unit) → BaireSpace Unit := by
      intro h1
      exact (TopologyByExample.baireSpace_of_isCompletelyMetrizableSpace : BaireSpace Unit)
    have v_baire : BaireSpace Unit := (i_3 v_completely_metrizable)
    exact v_baire
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.baireSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.baireSpace_iff h.some).2 s2
private theorem clause774 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (BaireSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule774 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies774 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause774 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule775 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.BiconnectedSpace X := by
  have s1 : TopologyByExample.BiconnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.BiconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Empty)
    have v_biconnected : TopologyByExample.BiconnectedSpace Empty := (i_1 v_subsingleton)
    exact v_biconnected
  have s2 : TopologyByExample.BiconnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.BiconnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Unit)
    have v_biconnected : TopologyByExample.BiconnectedSpace Unit := (i_1 v_subsingleton)
    exact v_biconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.biconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.biconnectedSpace_iff h.some).2 s2
private theorem clause775 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.BiconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule775 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies775 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause775 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule776 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.BihomogeneousSpace X := by
  have s1 : TopologyByExample.BihomogeneousSpace Empty := by
    have v_bihomogeneous : TopologyByExample.BihomogeneousSpace Empty :=
      TopologyByExample.PolishSpaces.bihomogeneous_of_isEmpty
    exact v_bihomogeneous
  have s2 : TopologyByExample.BihomogeneousSpace Unit := by
    have v_admits_topological_group_structure : TopologyByExample.AdmitsTopologicalGroupStructure
      Unit := TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_of_unique
    have i_1 : (TopologyByExample.AdmitsTopologicalGroupStructure Unit) →
      TopologyByExample.BihomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_bihomogeneous :
        TopologyByExample.BihomogeneousSpace Unit)
    have v_bihomogeneous : TopologyByExample.BihomogeneousSpace Unit := (i_1
      v_admits_topological_group_structure)
    exact v_bihomogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.bihomogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.bihomogeneousSpace_iff h.some).2 s2
private theorem clause776 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.BihomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule776 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies776 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨12, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause776 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule777 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CSpace X := by
  have s1 : TopologyByExample.CSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → AlexandrovDiscrete
      Empty := by
      intro h1 h2
      exact (TopologyByExample.alexandrovDiscrete_of_locallyConnectedSpace : AlexandrovDiscrete
        Empty)
    have v_alexandrov : AlexandrovDiscrete Empty := (i_3 v_locally_connected v_zero_dimensional)
    have i_4 : (AlexandrovDiscrete Empty) → TopologyByExample.BSpace Empty := by
      intro h1
      exact (TopologyByExample.bSpace_of_alexandrovDiscrete : TopologyByExample.BSpace Empty)
    have v_b_space : TopologyByExample.BSpace Empty := (i_4 v_alexandrov)
    have i_5 : (TopologyByExample.BSpace Empty) → TopologyByExample.CSpace Empty := by
      intro h1
      exact (TopologyByExample.cSpace_of_bSpace : TopologyByExample.CSpace Empty)
    have v_c_space : TopologyByExample.CSpace Empty := (i_5 v_b_space)
    exact v_c_space
  have s2 : TopologyByExample.CSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → AlexandrovDiscrete Unit := by
      intro h1
      exact (Finite.toAlexandrovDiscrete : AlexandrovDiscrete Unit)
    have v_alexandrov : AlexandrovDiscrete Unit := (i_2 v_finite)
    have i_3 : (AlexandrovDiscrete Unit) → TopologyByExample.BSpace Unit := by
      intro h1
      exact (TopologyByExample.bSpace_of_alexandrovDiscrete : TopologyByExample.BSpace Unit)
    have v_b_space : TopologyByExample.BSpace Unit := (i_3 v_alexandrov)
    have i_4 : (TopologyByExample.BSpace Unit) → TopologyByExample.CSpace Unit := by
      intro h1
      exact (TopologyByExample.cSpace_of_bSpace : TopologyByExample.CSpace Unit)
    have v_c_space : TopologyByExample.CSpace Unit := (i_4 v_b_space)
    exact v_c_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.cSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.cSpace_iff h.some).2 s2
private theorem clause777 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule777 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies777 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause777 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule778 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum := by
  have s1 : Cardinal.mk Empty ≤ 2 ^ Cardinal.continuum := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_2 : (TopologyByExample.RigidSpace Empty) → T0Space Empty := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Empty)
    have v_t0 : T0Space Empty := (i_2 v_rigid)
    have i_3 : (SecondCountableTopology Empty) → (T0Space Empty) → Cardinal.mk Empty ≤ 2 ^
      Cardinal.continuum := by
      intro h1 h2
      exact (TopologyByExample.cardinalityAtMostTwoToContinuum_of_secondCountable_t0 : Cardinal.mk
        Empty ≤ 2 ^ Cardinal.continuum)
    have v_cardinality_at_most_2_to_c : Cardinal.mk Empty ≤ 2 ^ Cardinal.continuum := (i_3
      v_second_countable v_t0)
    exact v_cardinality_at_most_2_to_c
  have s2 : Cardinal.mk Unit ≤ 2 ^ Cardinal.continuum := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_2 : (TopologyByExample.RigidSpace Unit) → T0Space Unit := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Unit)
    have v_t0 : T0Space Unit := (i_2 v_rigid)
    have i_3 : (SecondCountableTopology Unit) → (T0Space Unit) → Cardinal.mk Unit ≤ 2 ^
      Cardinal.continuum := by
      intro h1 h2
      exact (TopologyByExample.cardinalityAtMostTwoToContinuum_of_secondCountable_t0 : Cardinal.mk
        Unit ≤ 2 ^ Cardinal.continuum)
    have v_cardinality_at_most_2_to_c : Cardinal.mk Unit ≤ 2 ^ Cardinal.continuum := (i_3
      v_second_countable v_t0)
    exact v_cardinality_at_most_2_to_c
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.cardinalityAtMostTwoToContinuum_iff h.some).2 s1
  · exact (TopologyByExample.cardinalityAtMostTwoToContinuum_iff h.some).2 s2
private theorem clause778 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Cardinal.mk X ≤
    2 ^ Cardinal.continuum) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule778 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies778 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨14, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause778 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule779 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Cardinal.mk X ≤ Cardinal.continuum := by
  have s1 : Cardinal.mk Empty ≤ Cardinal.continuum := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_2 : (TopologyByExample.RigidSpace Empty) → T0Space Empty := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Empty)
    have v_t0 : T0Space Empty := (i_2 v_rigid)
    have i_3 : (SecondCountableTopology Empty) → (T0Space Empty) → Cardinal.mk Empty ≤
      Cardinal.continuum := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.secondCountable_t0_cardinalityAtMostContinuum :
        Cardinal.mk Empty ≤ Cardinal.continuum)
    have v_cardinality_at_most_c : Cardinal.mk Empty ≤ Cardinal.continuum := (i_3
      v_second_countable v_t0)
    exact v_cardinality_at_most_c
  have s2 : Cardinal.mk Unit ≤ Cardinal.continuum := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_2 : (TopologyByExample.RigidSpace Unit) → T0Space Unit := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Unit)
    have v_t0 : T0Space Unit := (i_2 v_rigid)
    have i_3 : (SecondCountableTopology Unit) → (T0Space Unit) → Cardinal.mk Unit ≤
      Cardinal.continuum := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.secondCountable_t0_cardinalityAtMostContinuum :
        Cardinal.mk Unit ≤ Cardinal.continuum)
    have v_cardinality_at_most_c : Cardinal.mk Unit ≤ Cardinal.continuum := (i_3 v_second_countable
      v_t0)
    exact v_cardinality_at_most_c
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.cardinalityAtMostContinuum_iff h.some).2 s1
  · exact (TopologyByExample.cardinalityAtMostContinuum_iff h.some).2 s2
private theorem clause779 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Cardinal.mk X ≤
    Cardinal.continuum) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule779 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies779 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨15, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause779 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule780 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ¬(Cardinal.mk X = Cardinal.continuum) := by
  have s1 : ¬(Cardinal.mk Empty = Cardinal.continuum) := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → Countable Empty := by
      intro h1
      exact (inferInstance : Countable Empty)
    have v_countable : Countable Empty := (i_2 v_finite)
    have i_3 : (Countable Empty) → Cardinal.mk Empty < Cardinal.continuum := by
      intro h1
      exact (TopologyByExample.countable_cardinalityLessThanContinuum : Cardinal.mk Empty <
        Cardinal.continuum)
    have v_cardinality_less_than_c : Cardinal.mk Empty < Cardinal.continuum := (i_3 v_countable)
    have i_4 : (Cardinal.mk Empty = Cardinal.continuum) → ¬(Cardinal.mk Empty < Cardinal.continuum)
      := by
      intro h1
      exact (TopologyByExample.cardinalityContinuum_not_less h1 : ¬(Cardinal.mk Empty <
        Cardinal.continuum))
    have v_cardinality_c : ¬(Cardinal.mk Empty = Cardinal.continuum) := fun hj ↦ (i_4 hj)
      v_cardinality_less_than_c
    exact v_cardinality_c
  have s2 : ¬(Cardinal.mk Unit = Cardinal.continuum) := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → Countable Unit := by
      intro h1
      exact (inferInstance : Countable Unit)
    have v_countable : Countable Unit := (i_2 v_finite)
    have i_3 : (Countable Unit) → Cardinal.mk Unit < Cardinal.continuum := by
      intro h1
      exact (TopologyByExample.countable_cardinalityLessThanContinuum : Cardinal.mk Unit <
        Cardinal.continuum)
    have v_cardinality_less_than_c : Cardinal.mk Unit < Cardinal.continuum := (i_3 v_countable)
    have i_4 : (Cardinal.mk Unit = Cardinal.continuum) → ¬(Cardinal.mk Unit < Cardinal.continuum)
      := by
      intro h1
      exact (TopologyByExample.cardinalityContinuum_not_less h1 : ¬(Cardinal.mk Unit <
        Cardinal.continuum))
    have v_cardinality_c : ¬(Cardinal.mk Unit = Cardinal.continuum) := fun hj ↦ (i_4 hj)
      v_cardinality_less_than_c
    exact v_cardinality_c
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact fun hx ↦ s1 ((TopologyByExample.cardinalityContinuum_iff h.some).1 hx)
  · exact fun hx ↦ s2 ((TopologyByExample.cardinalityContinuum_iff h.some).1 hx)
private theorem clause780 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ ¬(Cardinal.mk X
    = Cardinal.continuum) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule780 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies780 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨16, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause780 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule781 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Cardinal.mk X < Cardinal.continuum := by
  have s1 : Cardinal.mk Empty < Cardinal.continuum := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → Countable Empty := by
      intro h1
      exact (inferInstance : Countable Empty)
    have v_countable : Countable Empty := (i_2 v_finite)
    have i_3 : (Countable Empty) → Cardinal.mk Empty < Cardinal.continuum := by
      intro h1
      exact (TopologyByExample.countable_cardinalityLessThanContinuum : Cardinal.mk Empty <
        Cardinal.continuum)
    have v_cardinality_less_than_c : Cardinal.mk Empty < Cardinal.continuum := (i_3 v_countable)
    exact v_cardinality_less_than_c
  have s2 : Cardinal.mk Unit < Cardinal.continuum := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → Countable Unit := by
      intro h1
      exact (inferInstance : Countable Unit)
    have v_countable : Countable Unit := (i_2 v_finite)
    have i_3 : (Countable Unit) → Cardinal.mk Unit < Cardinal.continuum := by
      intro h1
      exact (TopologyByExample.countable_cardinalityLessThanContinuum : Cardinal.mk Unit <
        Cardinal.continuum)
    have v_cardinality_less_than_c : Cardinal.mk Unit < Cardinal.continuum := (i_3 v_countable)
    exact v_cardinality_less_than_c
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.cardinalityLessThanContinuum_iff h.some).2 s1
  · exact (TopologyByExample.cardinalityLessThanContinuum_iff h.some).2 s2
private theorem clause781 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Cardinal.mk X <
    Cardinal.continuum) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule781 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies781 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨17, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause781 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule782 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ¬(∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) := by
  have s1 : ¬(∃ s : Set Empty, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologicalSpace.SeparableSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Empty)
    have v_separable : TopologicalSpace.SeparableSpace Empty := (i_2 v_second_countable)
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_3 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_3 v_subsingleton)
    have i_4 : (IndiscreteTopology Empty) → TopologyByExample.UltraconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.UltraconnectedSpace Empty)
    have v_ultraconnected : TopologyByExample.UltraconnectedSpace Empty := (i_4 v_indiscrete)
    have i_5 : (TopologyByExample.UltraconnectedSpace Empty) → NormalSpace Empty := by
      intro h1
      exact (inferInstance : NormalSpace Empty)
    have v_normal : NormalSpace Empty := (i_5 v_ultraconnected)
    have i_6 : (TopologicalSpace.SeparableSpace Empty) → (∃ s : Set Empty, IsClosed s ∧ IsDiscrete
      s ∧ Cardinal.continuum ≤ Cardinal.mk s) → ¬(NormalSpace Empty) := by
      intro h1 h2
      exact (TopologyByExample.not_normalSpace_of_exists_closed_discrete_continuum_le h2 :
        ¬(NormalSpace Empty))
    have v_closed_discrete_continuum : ¬(∃ s : Set Empty, IsClosed s ∧ IsDiscrete s ∧
      Cardinal.continuum ≤ Cardinal.mk s) := fun hj ↦ (i_6 v_separable hj) v_normal
    exact v_closed_discrete_continuum
  have s2 : ¬(∃ s : Set Unit, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologicalSpace.SeparableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Unit)
    have v_separable : TopologicalSpace.SeparableSpace Unit := (i_2 v_second_countable)
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have i_3 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_3 v_fixed_point_property v_embeddable_in_real_line)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_4 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_4 v_cw_complex)
    have i_5 : (CompactSpace Unit) → (T2Space Unit) → NormalSpace Unit := by
      intro h1 h2
      exact (inferInstance : NormalSpace Unit)
    have v_normal : NormalSpace Unit := (i_5 v_compact v_t2)
    have i_6 : (TopologicalSpace.SeparableSpace Unit) → (∃ s : Set Unit, IsClosed s ∧ IsDiscrete s
      ∧ Cardinal.continuum ≤ Cardinal.mk s) → ¬(NormalSpace Unit) := by
      intro h1 h2
      exact (TopologyByExample.not_normalSpace_of_exists_closed_discrete_continuum_le h2 :
        ¬(NormalSpace Unit))
    have v_closed_discrete_continuum : ¬(∃ s : Set Unit, IsClosed s ∧ IsDiscrete s ∧
      Cardinal.continuum ≤ Cardinal.mk s) := fun hj ↦ (i_6 v_separable hj) v_normal
    exact v_closed_discrete_continuum
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact fun hx ↦ s1 ((TopologyByExample.Homeomorph.exists_closed_discrete_continuum_le_iff
    h.some).1 hx)
  · exact fun hx ↦ s2 ((TopologyByExample.Homeomorph.exists_closed_discrete_continuum_le_iff
    h.some).1 hx)
private theorem clause782 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ ¬(∃ s : Set X,
    IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule782 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies782 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨18, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause782 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule783 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CoherentSpace X := by
  have s1 : TopologyByExample.CoherentSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have i_2 : (T2Space Empty) → TopologyByExample.KCSpace Empty := by
      intro h1
      exact (TopologyByExample.kcSpace_of_t2Space : TopologyByExample.KCSpace Empty)
    have v_kc_space : TopologyByExample.KCSpace Empty := (i_2 v_t2)
    have i_3 : (TopologyByExample.KCSpace Empty) → TopologyByExample.CoherentSpace Empty := by
      intro h1
      exact (TopologyByExample.coherentSpace_of_kcSpace : TopologyByExample.CoherentSpace Empty)
    have v_coherent : TopologyByExample.CoherentSpace Empty := (i_3 v_kc_space)
    exact v_coherent
  have s2 : TopologyByExample.CoherentSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have i_2 : (T2Space Unit) → TopologyByExample.KCSpace Unit := by
      intro h1
      exact (TopologyByExample.kcSpace_of_t2Space : TopologyByExample.KCSpace Unit)
    have v_kc_space : TopologyByExample.KCSpace Unit := (i_2 v_t2)
    have i_3 : (TopologyByExample.KCSpace Unit) → TopologyByExample.CoherentSpace Unit := by
      intro h1
      exact (TopologyByExample.coherentSpace_of_kcSpace : TopologyByExample.CoherentSpace Unit)
    have v_coherent : TopologyByExample.CoherentSpace Unit := (i_3 v_kc_space)
    exact v_coherent
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.coherentSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.coherentSpace_iff h.some).2 s2
private theorem clause783 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CoherentSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule783 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies783 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨19, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause783 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule784 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    PrespectralSpace X := by
  have s1 : PrespectralSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → TopologicalSpace.NoetherianSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.NoetherianSpace Empty)
    have v_noetherian : TopologicalSpace.NoetherianSpace Empty := (i_2 v_finite)
    have i_3 : (TopologicalSpace.NoetherianSpace Empty) → PrespectralSpace Empty := by
      intro h1
      exact (inferInstance : PrespectralSpace Empty)
    have v_compact_open_basis : PrespectralSpace Empty := (i_3 v_noetherian)
    exact v_compact_open_basis
  have s2 : PrespectralSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → TopologicalSpace.NoetherianSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.NoetherianSpace Unit)
    have v_noetherian : TopologicalSpace.NoetherianSpace Unit := (i_2 v_finite)
    have i_3 : (TopologicalSpace.NoetherianSpace Unit) → PrespectralSpace Unit := by
      intro h1
      exact (inferInstance : PrespectralSpace Unit)
    have v_compact_open_basis : PrespectralSpace Unit := (i_3 v_noetherian)
    exact v_compact_open_basis
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.prespectralSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.prespectralSpace_iff h.some).2 s2
private theorem clause784 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (PrespectralSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule784 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies784 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨20, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause784 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule785 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CompactOpenHomeoGroup X := by
  have s1 : TopologyByExample.CompactOpenHomeoGroup Empty := by
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_1 : (TopologyByExample.RigidSpace Empty) → TopologyByExample.CompactOpenHomeoGroup Empty
      := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_compactOpenHomeoGroup :
        TopologyByExample.CompactOpenHomeoGroup Empty)
    have v_compact_open_homeo_group : TopologyByExample.CompactOpenHomeoGroup Empty := (i_1 v_rigid)
    exact v_compact_open_homeo_group
  have s2 : TopologyByExample.CompactOpenHomeoGroup Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.RigidSpace Unit) → TopologyByExample.CompactOpenHomeoGroup Unit
      := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_compactOpenHomeoGroup :
        TopologyByExample.CompactOpenHomeoGroup Unit)
    have v_compact_open_homeo_group : TopologyByExample.CompactOpenHomeoGroup Unit := (i_1 v_rigid)
    exact v_compact_open_homeo_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.compactOpenHomeoGroup_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.compactOpenHomeoGroup_iff h.some).2 s2
private theorem clause785 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule785 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies785 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause785 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule786 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    CompactSpace X := by
  have s1 : CompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    exact v_compact
  have s2 : CompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    exact v_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.compactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.compactSpace_iff h.some).2 s2
private theorem clause786 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (CompactSpace X)
    :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule786 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies786 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause786 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule787 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X := by
  have s1 : TopologicalSpace.IsCompletelyMetrizableSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologicalSpace.IsCompletelyMetrizableSpace Empty := by
      intro h1
      exact (TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology :
        TopologicalSpace.IsCompletelyMetrizableSpace Empty)
    have v_completely_metrizable : TopologicalSpace.IsCompletelyMetrizableSpace Empty := (i_2
      v_discrete)
    exact v_completely_metrizable
  have s2 : TopologicalSpace.IsCompletelyMetrizableSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.IsCompletelyMetrizableSpace Unit := by
      intro h1
      exact (TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology :
        TopologicalSpace.IsCompletelyMetrizableSpace Unit)
    have v_completely_metrizable : TopologicalSpace.IsCompletelyMetrizableSpace Unit := (i_2
      v_discrete)
    exact v_completely_metrizable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.isCompletelyMetrizableSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.isCompletelyMetrizableSpace_iff h.some).2 s2
private theorem clause787 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule787 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies787 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨24, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause787 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule788 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    CompletelyNormalSpace X := by
  have s1 : CompletelyNormalSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_3 v_locally_connected
      v_zero_dimensional)
    have i_4 : (PerfectlyNormalSpace Empty) → CompletelyNormalSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Empty)
    have v_completely_normal : CompletelyNormalSpace Empty := (i_4 v_perfectly_normal)
    exact v_completely_normal
  have s2 : CompletelyNormalSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → PerfectlyNormalSpace Unit := by
      intro h1
      exact (TopologyByExample.IndiscreteTopology.perfectlyNormalSpace : PerfectlyNormalSpace Unit)
    have v_perfectly_normal : PerfectlyNormalSpace Unit := (i_2 v_indiscrete)
    have i_3 : (PerfectlyNormalSpace Unit) → CompletelyNormalSpace Unit := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Unit)
    have v_completely_normal : CompletelyNormalSpace Unit := (i_3 v_perfectly_normal)
    exact v_completely_normal
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.completelyNormalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.completelyNormalSpace_iff h.some).2 s2
private theorem clause788 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (CompletelyNormalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule788 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies788 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause788 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule789 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    CompletelyRegularSpace X := by
  have s1 : CompletelyRegularSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_1 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_2 : (ZeroDimensionalSpace Empty) → CompletelyRegularSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyRegularSpace Empty)
    have v_completely_regular : CompletelyRegularSpace Empty := (i_2 v_zero_dimensional)
    exact v_completely_regular
  have s2 : CompletelyRegularSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ZeroDimensionalSpace Unit := by
      intro h1
      exact (inferInstance : ZeroDimensionalSpace Unit)
    have v_zero_dimensional : ZeroDimensionalSpace Unit := (i_2 v_discrete)
    have i_3 : (ZeroDimensionalSpace Unit) → CompletelyRegularSpace Unit := by
      intro h1
      exact (inferInstance : CompletelyRegularSpace Unit)
    have v_completely_regular : CompletelyRegularSpace Unit := (i_3 v_zero_dimensional)
    exact v_completely_regular
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.completelyRegularSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.completelyRegularSpace_iff h.some).2 s2
private theorem clause789 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (CompletelyRegularSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule789 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies789 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause789 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule790 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    PreconnectedSpace X := by
  have s1 : PreconnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.BiconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Empty)
    have v_biconnected : TopologyByExample.BiconnectedSpace Empty := (i_1 v_subsingleton)
    have i_2 : (TopologyByExample.BiconnectedSpace Empty) → PreconnectedSpace Empty := by
      intro h1
      exact (inferInstance : PreconnectedSpace Empty)
    have v_connected : PreconnectedSpace Empty := (i_2 v_biconnected)
    exact v_connected
  have s2 : PreconnectedSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have i_1 : (TopologyByExample.FixedPointProperty Unit) → PreconnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_preconnected : PreconnectedSpace
        Unit)
    have v_connected : PreconnectedSpace Unit := (i_1 v_fixed_point_property)
    exact v_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.preconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.preconnectedSpace_iff h.some).2 s2
private theorem clause790 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (PreconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule790 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies790 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause790 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule791 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ¬(TopologyByExample.ContainsBetaNat X) := by
  have s1 : ¬(TopologyByExample.ContainsBetaNat Empty) := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_2 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_2 v_subsingleton)
    have i_3 : (IndiscreteTopology Empty) → SeqCompactSpace Empty := by
      intro h1
      exact (inferInstance : SeqCompactSpace Empty)
    have v_sequentially_compact : SeqCompactSpace Empty := (i_3 v_indiscrete)
    have i_4 : (TopologyByExample.ContainsBetaNat Empty) → (T2Space Empty) → ¬(SeqCompactSpace
      Empty) := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.containsBetaNat_t2_not_seqCompact :
        ¬(SeqCompactSpace Empty))
    have v_contains_beta_nat : ¬(TopologyByExample.ContainsBetaNat Empty) := fun hj ↦ (i_4 hj v_t2)
      v_sequentially_compact
    exact v_contains_beta_nat
  have s2 : ¬(TopologyByExample.ContainsBetaNat Unit) := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_2 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_2 v_subsingleton)
    have i_3 : (IndiscreteTopology Unit) → SeqCompactSpace Unit := by
      intro h1
      exact (inferInstance : SeqCompactSpace Unit)
    have v_sequentially_compact : SeqCompactSpace Unit := (i_3 v_indiscrete)
    have i_4 : (TopologyByExample.ContainsBetaNat Unit) → (T2Space Unit) → ¬(SeqCompactSpace Unit)
      := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.containsBetaNat_t2_not_seqCompact :
        ¬(SeqCompactSpace Unit))
    have v_contains_beta_nat : ¬(TopologyByExample.ContainsBetaNat Unit) := fun hj ↦ (i_4 hj v_t2)
      v_sequentially_compact
    exact v_contains_beta_nat
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact fun hx ↦ s1 ((TopologyByExample.Homeomorph.containsBetaNat_iff h.some).1 hx)
  · exact fun hx ↦ s2 ((TopologyByExample.Homeomorph.containsBetaNat_iff h.some).1 hx)
private theorem clause791 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.ContainsBetaNat X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule791 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies791 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨28, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause791 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule792 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CoreCompactSpace X := by
  have s1 : TopologyByExample.CoreCompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_2 : (LocallyConnectedSpace Empty) → (TopologyByExample.EmbeddableInRealLine Empty) →
      LocallyCompactSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.locallyConnected_embeddableInRealLine_locallyCompact :
        LocallyCompactSpace Empty)
    have v_locally_compact : LocallyCompactSpace Empty := (i_2 v_locally_connected
      v_embeddable_in_real_line)
    have i_3 : (LocallyCompactSpace Empty) → TopologyByExample.CoreCompactSpace Empty := by
      intro h1
      exact (TopologyByExample.coreCompactSpace_of_locallyCompactSpace :
        TopologyByExample.CoreCompactSpace Empty)
    have v_core_compact : TopologyByExample.CoreCompactSpace Empty := (i_3 v_locally_compact)
    exact v_core_compact
  have s2 : TopologyByExample.CoreCompactSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → (CompactSpace Unit) → LocallyCompactSpace
      Unit := by
      intro h1 h2
      exact (TopologyByExample.CWComplexes.cw_compact_locallyCompact : LocallyCompactSpace Unit)
    have v_locally_compact : LocallyCompactSpace Unit := (i_2 v_cw_complex v_compact)
    have i_3 : (LocallyCompactSpace Unit) → TopologyByExample.CoreCompactSpace Unit := by
      intro h1
      exact (TopologyByExample.coreCompactSpace_of_locallyCompactSpace :
        TopologyByExample.CoreCompactSpace Unit)
    have v_core_compact : TopologyByExample.CoreCompactSpace Unit := (i_3 v_locally_compact)
    exact v_core_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.coreCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.coreCompactSpace_iff h.some).2 s2
private theorem clause792 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CoreCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule792 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies792 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨30, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause792 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule793 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CorsonCompactSpace X := by
  have s1 : TopologyByExample.CorsonCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_2 v_cw_complex)
    have i_3 : (Finite Empty) → (T2Space Empty) → TopologyByExample.EberleinCompactSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_eberleinCompact :
        TopologyByExample.EberleinCompactSpace Empty)
    have v_eberlein_compact : TopologyByExample.EberleinCompactSpace Empty := (i_3 v_finite v_t2)
    have i_4 : (TopologyByExample.EberleinCompactSpace Empty) →
      TopologyByExample.CorsonCompactSpace Empty := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.eberleinCompact_corsonCompact :
        TopologyByExample.CorsonCompactSpace Empty)
    have v_corson_compact : TopologyByExample.CorsonCompactSpace Empty := (i_4 v_eberlein_compact)
    exact v_corson_compact
  have s2 : TopologyByExample.CorsonCompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (Finite Unit) → (T2Space Unit) → TopologyByExample.EberleinCompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_eberleinCompact :
        TopologyByExample.EberleinCompactSpace Unit)
    have v_eberlein_compact : TopologyByExample.EberleinCompactSpace Unit := (i_3 v_finite v_t2)
    have i_4 : (TopologyByExample.EberleinCompactSpace Unit) → TopologyByExample.CorsonCompactSpace
      Unit := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.eberleinCompact_corsonCompact :
        TopologyByExample.CorsonCompactSpace Unit)
    have v_corson_compact : TopologyByExample.CorsonCompactSpace Unit := (i_4 v_eberlein_compact)
    exact v_corson_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.corsonCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.corsonCompactSpace_iff h.some).2 s2
private theorem clause793 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CorsonCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule793 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies793 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨31, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause793 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule794 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable := by
  have s1 : ∀ S : Set (Set Empty), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologicalSpace.SeparableSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Empty)
    have v_separable : TopologicalSpace.SeparableSpace Empty := (i_2 v_second_countable)
    have i_3 : (TopologicalSpace.SeparableSpace Empty) → ∀ S : Set (Set Empty), (∀ s ∈ S, IsOpen s
      ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable := by
      intro h1
      exact (TopologyByExample.countableChainCondition_of_separableSpace : ∀ S : Set (Set Empty),
        (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)
    have v_countable_chain_condition : ∀ S : Set (Set Empty), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := (i_3 v_separable)
    exact v_countable_chain_condition
  have s2 : ∀ S : Set (Set Unit), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologicalSpace.SeparableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Unit)
    have v_separable : TopologicalSpace.SeparableSpace Unit := (i_2 v_second_countable)
    have i_3 : (TopologicalSpace.SeparableSpace Unit) → ∀ S : Set (Set Unit), (∀ s ∈ S, IsOpen s ∧
      s.Nonempty) → S.PairwiseDisjoint id → S.Countable := by
      intro h1
      exact (TopologyByExample.countableChainCondition_of_separableSpace : ∀ S : Set (Set Unit), (∀
        s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)
    have v_countable_chain_condition : ∀ S : Set (Set Unit), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := (i_3 v_separable)
    exact v_countable_chain_condition
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countableChainCondition_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countableChainCondition_iff h.some).2 s2
private theorem clause794 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (∀ S : Set (Set
    X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule794 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies794 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause794 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule795 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountableDenseHomogeneousSpace X := by
  have s1 : TopologyByExample.CountableDenseHomogeneousSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.CountableDenseHomogeneousSpace Empty :=
      by
      intro h1
      exact (TopologyByExample.PolishSpaces.countableDenseHomogeneous_of_discrete :
        TopologyByExample.CountableDenseHomogeneousSpace Empty)
    have v_countable_dense_homogeneous : TopologyByExample.CountableDenseHomogeneousSpace Empty :=
      (i_2 v_discrete)
    exact v_countable_dense_homogeneous
  have s2 : TopologyByExample.CountableDenseHomogeneousSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.CountableDenseHomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.countableDenseHomogeneous_of_discrete :
        TopologyByExample.CountableDenseHomogeneousSpace Unit)
    have v_countable_dense_homogeneous : TopologyByExample.CountableDenseHomogeneousSpace Unit :=
      (i_2 v_discrete)
    exact v_countable_dense_homogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countableDenseHomogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countableDenseHomogeneousSpace_iff h.some).2 s2
private theorem clause795 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountableDenseHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule795 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies795 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause795 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule796 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountableDimensionalSpace X := by
  have s1 : TopologyByExample.CountableDimensionalSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      TopologyByExample.CountableDimensionalSpace Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_countableDimensional :
        TopologyByExample.CountableDimensionalSpace Empty)
    have v_countable_dimensional : TopologyByExample.CountableDimensionalSpace Empty := (i_1
      v_embeddable_in_real_line)
    exact v_countable_dimensional
  have s2 : TopologyByExample.CountableDimensionalSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) →
      TopologyByExample.CountableDimensionalSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_countableDimensional :
        TopologyByExample.CountableDimensionalSpace Unit)
    have v_countable_dimensional : TopologyByExample.CountableDimensionalSpace Unit := (i_1
      v_embeddable_in_real_line)
    exact v_countable_dimensional
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countableDimensionalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countableDimensionalSpace_iff h.some).2 s2
private theorem clause796 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountableDimensionalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule796 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies796 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨34, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause796 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule797 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
  have s1 : ∀ s : Set Empty, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → LindelofSpace Empty := by
      intro h1
      exact (inferInstance : LindelofSpace Empty)
    have v_lindelof : LindelofSpace Empty := (i_2 v_second_countable)
    have i_3 : (LindelofSpace Empty) → ∀ s : Set Empty, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
      intro h1
      exact (TopologyByExample.countableExtent_of_lindelofSpace : ∀ s : Set Empty, ¬ s.Countable →
        ∃ x, AccPt x (𝓟 s))
    have v_countable_extent : ∀ s : Set Empty, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := (i_3
      v_lindelof)
    exact v_countable_extent
  have s2 : ∀ s : Set Unit, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → LindelofSpace Unit := by
      intro h1
      exact (inferInstance : LindelofSpace Unit)
    have v_lindelof : LindelofSpace Unit := (i_2 v_second_countable)
    have i_3 : (LindelofSpace Unit) → ∀ s : Set Unit, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
      intro h1
      exact (TopologyByExample.countableExtent_of_lindelofSpace : ∀ s : Set Unit, ¬ s.Countable → ∃
        x, AccPt x (𝓟 s))
    have v_countable_extent : ∀ s : Set Unit, ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := (i_3 v_lindelof)
    exact v_countable_extent
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countableExtent_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countableExtent_iff h.some).2 s2
private theorem clause797 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (∀ s : Set X, ¬
    s.Countable → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule797 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies797 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨35, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause797 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule798 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountableHomeomorphismGroup X := by
  have s1 : TopologyByExample.CountableHomeomorphismGroup Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.CountableHomeomorphismGroup Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_countableHomeomorphismGroup :
        TopologyByExample.CountableHomeomorphismGroup Empty)
    have v_countable_homeomorphism_group : TopologyByExample.CountableHomeomorphismGroup Empty :=
      (i_1 v_subsingleton)
    exact v_countable_homeomorphism_group
  have s2 : TopologyByExample.CountableHomeomorphismGroup Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.CountableHomeomorphismGroup Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_countableHomeomorphismGroup :
        TopologyByExample.CountableHomeomorphismGroup Unit)
    have v_countable_homeomorphism_group : TopologyByExample.CountableHomeomorphismGroup Unit :=
      (i_1 v_subsingleton)
    exact v_countable_homeomorphism_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countableHomeomorphismGroup_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countableHomeomorphismGroup_iff h.some).2 s2
private theorem clause798 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountableHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule798 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies798 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨36, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause798 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule799 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountablyTightSpace X := by
  have s1 : TopologyByExample.CountablyTightSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologyByExample.HereditarilySeparableSpace Empty
      := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_hereditarilySeparable :
        TopologyByExample.HereditarilySeparableSpace Empty)
    have v_hereditarily_separable : TopologyByExample.HereditarilySeparableSpace Empty := (i_2
      v_second_countable)
    have i_3 : (TopologyByExample.HereditarilySeparableSpace Empty) →
      TopologyByExample.CountablyTightSpace Empty := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.hereditarilySeparable_countablyTight :
        TopologyByExample.CountablyTightSpace Empty)
    have v_countable_tightness : TopologyByExample.CountablyTightSpace Empty := (i_3
      v_hereditarily_separable)
    exact v_countable_tightness
  have s2 : TopologyByExample.CountablyTightSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologyByExample.HereditarilySeparableSpace Unit
      := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_hereditarilySeparable :
        TopologyByExample.HereditarilySeparableSpace Unit)
    have v_hereditarily_separable : TopologyByExample.HereditarilySeparableSpace Unit := (i_2
      v_second_countable)
    have i_3 : (TopologyByExample.HereditarilySeparableSpace Unit) →
      TopologyByExample.CountablyTightSpace Unit := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.hereditarilySeparable_countablyTight :
        TopologyByExample.CountablyTightSpace Unit)
    have v_countable_tightness : TopologyByExample.CountablyTightSpace Unit := (i_3
      v_hereditarily_separable)
    exact v_countable_tightness
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countablyTightSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countablyTightSpace_iff h.some).2 s2
private theorem clause799 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountablyTightSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule799 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies799 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause799 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule800 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Countable X := by
  have s1 : Countable Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → Countable Empty := by
      intro h1
      exact (inferInstance : Countable Empty)
    have v_countable : Countable Empty := (i_2 v_finite)
    exact v_countable
  have s2 : Countable Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → Countable Unit := by
      intro h1
      exact (inferInstance : Countable Unit)
    have v_countable : Countable Unit := (i_2 v_finite)
    exact v_countable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countable_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countable_iff h.some).2 s2
private theorem clause800 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Countable X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule800 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies800 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause800 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule801 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    CountablyCompactSpace X := by
  have s1 : CountablyCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    have i_3 : (CompactSpace Empty) → CountablyCompactSpace Empty := by
      intro h1
      exact (inferInstance : CountablyCompactSpace Empty)
    have v_countably_compact : CountablyCompactSpace Empty := (i_3 v_compact)
    exact v_countably_compact
  have s2 : CountablyCompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → CountablyCompactSpace Unit := by
      intro h1
      exact (inferInstance : CountablyCompactSpace Unit)
    have v_countably_compact : CountablyCompactSpace Unit := (i_2 v_compact)
    exact v_countably_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countablyCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countablyCompactSpace_iff h.some).2 s2
private theorem clause801 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule801 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies801 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause801 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule802 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountablyMetacompactSpace X := by
  have s1 : TopologyByExample.CountablyMetacompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_3 v_locally_connected
      v_zero_dimensional)
    have i_4 : (PerfectlyNormalSpace Empty) → TopologyByExample.CountablyParacompactSpace Empty :=
      by
      intro h1
      exact (TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace :
        TopologyByExample.CountablyParacompactSpace Empty)
    have v_countably_paracompact : TopologyByExample.CountablyParacompactSpace Empty := (i_4
      v_perfectly_normal)
    have i_5 : (TopologyByExample.CountablyParacompactSpace Empty) →
      TopologyByExample.CountablyMetacompactSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.CountablyMetacompactSpace Empty)
    have v_countably_metacompact : TopologyByExample.CountablyMetacompactSpace Empty := (i_5
      v_countably_paracompact)
    exact v_countably_metacompact
  have s2 : TopologyByExample.CountablyMetacompactSpace Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.RigidSpace Unit) → T0Space Unit := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Unit)
    have v_t0 : T0Space Unit := (i_1 v_rigid)
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_2 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_2 v_fixed_point_property v_embeddable_in_real_line)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_3 v_cw_complex)
    have i_4 : (CompactSpace Unit) → (T2Space Unit) → NormalSpace Unit := by
      intro h1 h2
      exact (inferInstance : NormalSpace Unit)
    have v_normal : NormalSpace Unit := (i_4 v_compact v_t2)
    have v_subsingleton : Subsingleton Unit := inferInstance
    have c_nonempty : Nonempty Unit := inferInstance
    have i_5 : (Subsingleton Unit) → (Nonempty Unit) → TopologyByExample.HasDispersionPoint Unit :=
      by
      intro h1 c1
      exact (inferInstance : TopologyByExample.HasDispersionPoint Unit)
    have v_has_dispersion_point : TopologyByExample.HasDispersionPoint Unit := (i_5 v_subsingleton
      c_nonempty)
    have i_6 : (TopologyByExample.CWComplexSpace Unit) → LocallyConnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Unit)
    have v_locally_connected : LocallyConnectedSpace Unit := (i_6 v_cw_complex)
    have i_7 : (T0Space Unit) → (NormalSpace Unit) → (TopologyByExample.HasDispersionPoint Unit) →
      (LocallyConnectedSpace Unit) → TopologyByExample.CountablyMetacompactSpace Unit := by
      intro h1 h2 h3 h4
      exact
        (countablyMetacompactSpace_of_t0_normal_hasDispersionPoint_locallyConnected
        : TopologyByExample.CountablyMetacompactSpace Unit)
    have v_countably_metacompact : TopologyByExample.CountablyMetacompactSpace Unit := (i_7 v_t0
      v_normal v_has_dispersion_point v_locally_connected)
    exact v_countably_metacompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countablyMetacompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countablyMetacompactSpace_iff h.some).2 s2
private theorem clause802 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountablyMetacompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule802 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies802 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause802 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule803 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CountablyParacompactSpace X := by
  have s1 : TopologyByExample.CountablyParacompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_3 v_locally_connected
      v_zero_dimensional)
    have i_4 : (PerfectlyNormalSpace Empty) → TopologyByExample.CountablyParacompactSpace Empty :=
      by
      intro h1
      exact (TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace :
        TopologyByExample.CountablyParacompactSpace Empty)
    have v_countably_paracompact : TopologyByExample.CountablyParacompactSpace Empty := (i_4
      v_perfectly_normal)
    exact v_countably_paracompact
  have s2 : TopologyByExample.CountablyParacompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → PerfectlyNormalSpace Unit := by
      intro h1
      exact (TopologyByExample.IndiscreteTopology.perfectlyNormalSpace : PerfectlyNormalSpace Unit)
    have v_perfectly_normal : PerfectlyNormalSpace Unit := (i_2 v_indiscrete)
    have i_3 : (PerfectlyNormalSpace Unit) → TopologyByExample.CountablyParacompactSpace Unit := by
      intro h1
      exact (TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace :
        TopologyByExample.CountablyParacompactSpace Unit)
    have v_countably_paracompact : TopologyByExample.CountablyParacompactSpace Unit := (i_3
      v_perfectly_normal)
    exact v_countably_paracompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.countablyParacompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.countablyParacompactSpace_iff h.some).2 s2
private theorem clause803 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule803 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies803 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause803 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule804 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CWComplexSpace X := by
  have s1 : TopologyByExample.CWComplexSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    exact v_cw_complex
  have s2 : TopologyByExample.CWComplexSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    exact v_cw_complex
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.cwComplexSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.cwComplexSpace_iff h.some).2 s2
private theorem clause804 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.CWComplexSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule804 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies804 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨42, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause804 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule805 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.DSpace X := by
  have s1 : TopologyByExample.DSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have i_2 : (T2Space Empty) → T1Space Empty := by
      intro h1
      exact (inferInstance : T1Space Empty)
    have v_t1 : T1Space Empty := (i_2 v_t2)
    have i_3 : (T1Space Empty) → TopologyByExample.DSpace Empty := by
      intro h1
      exact (TopologyByExample.dSpace_of_t1Space : TopologyByExample.DSpace Empty)
    have v_d_space : TopologyByExample.DSpace Empty := (i_3 v_t1)
    exact v_d_space
  have s2 : TopologyByExample.DSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have i_2 : (T2Space Unit) → T1Space Unit := by
      intro h1
      exact (inferInstance : T1Space Unit)
    have v_t1 : T1Space Unit := (i_2 v_t2)
    have i_3 : (T1Space Unit) → TopologyByExample.DSpace Unit := by
      intro h1
      exact (TopologyByExample.dSpace_of_t1Space : TopologyByExample.DSpace Unit)
    have v_d_space : TopologyByExample.DSpace Unit := (i_3 v_t1)
    exact v_d_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.dSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.dSpace_iff h.some).2 s2
private theorem clause805 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.DSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule805 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies805 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨43, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause805 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule806 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.DimAtMostOneSpace X := by
  have s1 : TopologyByExample.DimAtMostOneSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → TopologyByExample.DimAtMostOneSpace
      Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_dimAtMostOne :
        TopologyByExample.DimAtMostOneSpace Empty)
    have v_dim_at_most_one : TopologyByExample.DimAtMostOneSpace Empty := (i_1
      v_embeddable_in_real_line)
    exact v_dim_at_most_one
  have s2 : TopologyByExample.DimAtMostOneSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → TopologyByExample.DimAtMostOneSpace
      Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_dimAtMostOne :
        TopologyByExample.DimAtMostOneSpace Unit)
    have v_dim_at_most_one : TopologyByExample.DimAtMostOneSpace Unit := (i_1
      v_embeddable_in_real_line)
    exact v_dim_at_most_one
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.dimAtMostOneSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.dimAtMostOneSpace_iff h.some).2 s2
private theorem clause806 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.DimAtMostOneSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule806 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies806 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨44, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause806 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule807 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    DiscreteTopology X := by
  have s1 : DiscreteTopology Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    exact v_discrete
  have s2 : DiscreteTopology Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    exact v_discrete
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.discreteTopology_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.discreteTopology_iff h.some).2 s2
private theorem clause807 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (DiscreteTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule807 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies807 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause807 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule808 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.DyadicSpace X := by
  have s1 : TopologyByExample.DyadicSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_2 v_cw_complex)
    have i_3 : (Finite Empty) → (T2Space Empty) → TopologyByExample.DyadicSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_dyadic : TopologyByExample.DyadicSpace
        Empty)
    have v_dyadic : TopologyByExample.DyadicSpace Empty := (i_3 v_finite v_t2)
    exact v_dyadic
  have s2 : TopologyByExample.DyadicSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (Finite Unit) → (T2Space Unit) → TopologyByExample.DyadicSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_dyadic : TopologyByExample.DyadicSpace
        Unit)
    have v_dyadic : TopologyByExample.DyadicSpace Unit := (i_3 v_finite v_t2)
    exact v_dyadic
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.dyadicSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.dyadicSpace_iff h.some).2 s2
private theorem clause808 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.DyadicSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule808 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies808 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨46, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause808 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule809 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.EberleinCompactSpace X := by
  have s1 : TopologyByExample.EberleinCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_2 v_cw_complex)
    have i_3 : (Finite Empty) → (T2Space Empty) → TopologyByExample.EberleinCompactSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_eberleinCompact :
        TopologyByExample.EberleinCompactSpace Empty)
    have v_eberlein_compact : TopologyByExample.EberleinCompactSpace Empty := (i_3 v_finite v_t2)
    exact v_eberlein_compact
  have s2 : TopologyByExample.EberleinCompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (Finite Unit) → (T2Space Unit) → TopologyByExample.EberleinCompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.CompactHausdorff.finite_t2_eberleinCompact :
        TopologyByExample.EberleinCompactSpace Unit)
    have v_eberlein_compact : TopologyByExample.EberleinCompactSpace Unit := (i_3 v_finite v_t2)
    exact v_eberlein_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.eberleinCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.eberleinCompactSpace_iff h.some).2 s2
private theorem clause809 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.EberleinCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule809 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies809 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨47, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause809 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule810 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.EmbeddableInRealLine X := by
  have s1 : TopologyByExample.EmbeddableInRealLine Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    exact v_embeddable_in_real_line
  have s2 : TopologyByExample.EmbeddableInRealLine Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    exact v_embeddable_in_real_line
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.embeddableInRealLine_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.embeddableInRealLine_iff h.some).2 s2
private theorem clause810 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.EmbeddableInRealLine X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule810 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies810 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause810 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule811 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ExtremallyDisconnected X := by
  have s1 : ExtremallyDisconnected Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → ExtremallyDisconnected Empty := by
      intro h1
      exact (inferInstance : ExtremallyDisconnected Empty)
    have v_extremally_disconnected : ExtremallyDisconnected Empty := (i_2 v_discrete)
    exact v_extremally_disconnected
  have s2 : ExtremallyDisconnected Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ExtremallyDisconnected Unit := by
      intro h1
      exact (inferInstance : ExtremallyDisconnected Unit)
    have v_extremally_disconnected : ExtremallyDisconnected Unit := (i_2 v_discrete)
    exact v_extremally_disconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.extremallyDisconnected_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.extremallyDisconnected_iff h.some).2 s2
private theorem clause811 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (ExtremallyDisconnected X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule811 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies811 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨50, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause811 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule812 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FSpace X := by
  have s1 : TopologyByExample.FSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → TopologyByExample.FSpace Empty := by
      intro h1
      exact (TopologyByExample.finite_fSpace : TopologyByExample.FSpace Empty)
    have v_f_space : TopologyByExample.FSpace Empty := (i_2 v_finite)
    exact v_f_space
  have s2 : TopologyByExample.FSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → TopologyByExample.FSpace Unit := by
      intro h1
      exact (TopologyByExample.finite_fSpace : TopologyByExample.FSpace Unit)
    have v_f_space : TopologyByExample.FSpace Unit := (i_2 v_finite)
    exact v_f_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.fSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.fSpace_iff h.some).2 s2
private theorem clause812 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule812 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies812 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨51, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause812 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule813 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteCantorBendixsonRankSpace X := by
  have s1 : TopologyByExample.FiniteCantorBendixsonRankSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.FiniteCantorBendixsonRankSpace Empty :=
      by
      intro h1
      exact (TopologyByExample.finiteCantorBendixsonRankSpace_of_discreteTopology :
        TopologyByExample.FiniteCantorBendixsonRankSpace Empty)
    have v_finite_cantor_bendixson_rank : TopologyByExample.FiniteCantorBendixsonRankSpace Empty :=
      (i_2 v_discrete)
    exact v_finite_cantor_bendixson_rank
  have s2 : TopologyByExample.FiniteCantorBendixsonRankSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.FiniteCantorBendixsonRankSpace Unit := by
      intro h1
      exact (TopologyByExample.finiteCantorBendixsonRankSpace_of_discreteTopology :
        TopologyByExample.FiniteCantorBendixsonRankSpace Unit)
    have v_finite_cantor_bendixson_rank : TopologyByExample.FiniteCantorBendixsonRankSpace Unit :=
      (i_2 v_discrete)
    exact v_finite_cantor_bendixson_rank
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finiteCantorBendixsonRankSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finiteCantorBendixsonRankSpace_iff h.some).2 s2
private theorem clause813 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteCantorBendixsonRankSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule813 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies813 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨52, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause813 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule814 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteDimensionalSpace X := by
  have s1 : TopologyByExample.FiniteDimensionalSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → TopologyByExample.DimAtMostOneSpace
      Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_dimAtMostOne :
        TopologyByExample.DimAtMostOneSpace Empty)
    have v_dim_at_most_one : TopologyByExample.DimAtMostOneSpace Empty := (i_1
      v_embeddable_in_real_line)
    have i_2 : (TopologyByExample.DimAtMostOneSpace Empty) →
      TopologyByExample.FiniteDimensionalSpace Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.dimAtMostOne_finiteDimensional :
        TopologyByExample.FiniteDimensionalSpace Empty)
    have v_finite_dimensional : TopologyByExample.FiniteDimensionalSpace Empty := (i_2
      v_dim_at_most_one)
    exact v_finite_dimensional
  have s2 : TopologyByExample.FiniteDimensionalSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → TopologyByExample.DimAtMostOneSpace
      Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_dimAtMostOne :
        TopologyByExample.DimAtMostOneSpace Unit)
    have v_dim_at_most_one : TopologyByExample.DimAtMostOneSpace Unit := (i_1
      v_embeddable_in_real_line)
    have i_2 : (TopologyByExample.DimAtMostOneSpace Unit) →
      TopologyByExample.FiniteDimensionalSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.dimAtMostOne_finiteDimensional :
        TopologyByExample.FiniteDimensionalSpace Unit)
    have v_finite_dimensional : TopologyByExample.FiniteDimensionalSpace Unit := (i_2
      v_dim_at_most_one)
    exact v_finite_dimensional
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finiteDimensionalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finiteDimensionalSpace_iff h.some).2 s2
private theorem clause814 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteDimensionalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule814 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies814 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨53, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause814 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule815 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteFundamentalGroupSpace X := by
  have s1 : TopologyByExample.FiniteFundamentalGroupSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.FiniteFundamentalGroupSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finiteFundamentalGroup :
        TopologyByExample.FiniteFundamentalGroupSpace Empty)
    have v_finite_fundamental_group : TopologyByExample.FiniteFundamentalGroupSpace Empty := (i_1
      v_subsingleton)
    exact v_finite_fundamental_group
  have s2 : TopologyByExample.FiniteFundamentalGroupSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.FiniteFundamentalGroupSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finiteFundamentalGroup :
        TopologyByExample.FiniteFundamentalGroupSpace Unit)
    have v_finite_fundamental_group : TopologyByExample.FiniteFundamentalGroupSpace Unit := (i_1
      v_subsingleton)
    exact v_finite_fundamental_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finiteFundamentalGroupSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finiteFundamentalGroupSpace_iff h.some).2 s2
private theorem clause815 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule815 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies815 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨54, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause815 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule816 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FiniteHomeomorphismGroup X := by
  have s1 : TopologyByExample.FiniteHomeomorphismGroup Empty := by
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_1 : (TopologyByExample.RigidSpace Empty) → TopologyByExample.FiniteHomeomorphismGroup
      Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_finiteHomeomorphismGroup :
        TopologyByExample.FiniteHomeomorphismGroup Empty)
    have v_finite_homeomorphism_group : TopologyByExample.FiniteHomeomorphismGroup Empty := (i_1
      v_rigid)
    exact v_finite_homeomorphism_group
  have s2 : TopologyByExample.FiniteHomeomorphismGroup Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.RigidSpace Unit) → TopologyByExample.FiniteHomeomorphismGroup
      Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.rigid_finiteHomeomorphismGroup :
        TopologyByExample.FiniteHomeomorphismGroup Unit)
    have v_finite_homeomorphism_group : TopologyByExample.FiniteHomeomorphismGroup Unit := (i_1
      v_rigid)
    exact v_finite_homeomorphism_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finiteHomeomorphismGroup_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finiteHomeomorphismGroup_iff h.some).2 s2
private theorem clause816 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FiniteHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule816 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies816 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨55, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause816 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule817 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Finite X := by
  have s1 : Finite Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    exact v_finite
  have s2 : Finite Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    exact v_finite
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finite_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finite_iff h.some).2 s2
private theorem clause817 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (Finite X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule817 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies817 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause817 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule818 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X := by
  have s1 : TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.FiniteFundamentalGroupSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finiteFundamentalGroup :
        TopologyByExample.FiniteFundamentalGroupSpace Empty)
    have v_finite_fundamental_group : TopologyByExample.FiniteFundamentalGroupSpace Empty := (i_1
      v_subsingleton)
    have i_2 : (TopologyByExample.FiniteFundamentalGroupSpace Empty) →
      TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.finiteFundamentalGroup_finitelyGeneratedFundamentalGroup
        : TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Empty)
    have v_finitely_generated_fundamental_group :
      TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Empty := (i_2
      v_finite_fundamental_group)
    exact v_finitely_generated_fundamental_group
  have s2 : TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.FiniteFundamentalGroupSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finiteFundamentalGroup :
        TopologyByExample.FiniteFundamentalGroupSpace Unit)
    have v_finite_fundamental_group : TopologyByExample.FiniteFundamentalGroupSpace Unit := (i_1
      v_subsingleton)
    have i_2 : (TopologyByExample.FiniteFundamentalGroupSpace Unit) →
      TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.finiteFundamentalGroup_finitelyGeneratedFundamentalGroup
        : TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Unit)
    have v_finitely_generated_fundamental_group :
      TopologyByExample.FinitelyGeneratedFundamentalGroupSpace Unit := (i_2
      v_finite_fundamental_group)
    exact v_finitely_generated_fundamental_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff h.some).2 s2
private theorem clause818 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FinitelyGeneratedFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule818 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies818 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨57, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause818 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule819 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyGeneratedHomologySpace X := by
  have s1 : TopologyByExample.FinitelyGeneratedHomologySpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.FinitelyGeneratedHomologySpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finitelyGeneratedHomology :
        TopologyByExample.FinitelyGeneratedHomologySpace Empty)
    have v_finitely_generated_homology : TopologyByExample.FinitelyGeneratedHomologySpace Empty :=
      (i_1 v_subsingleton)
    exact v_finitely_generated_homology
  have s2 : TopologyByExample.FinitelyGeneratedHomologySpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.FinitelyGeneratedHomologySpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_finitelyGeneratedHomology :
        TopologyByExample.FinitelyGeneratedHomologySpace Unit)
    have v_finitely_generated_homology : TopologyByExample.FinitelyGeneratedHomologySpace Unit :=
      (i_1 v_subsingleton)
    exact v_finitely_generated_homology
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finitelyGeneratedHomologySpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finitelyGeneratedHomologySpace_iff h.some).2 s2
private theorem clause819 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FinitelyGeneratedHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule819 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies819 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨58, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause819 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule820 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyManyOrbitsSpace X := by
  have s1 : TopologyByExample.FinitelyManyOrbitsSpace Empty := by
    have v_homogeneous : TopologyByExample.HomogeneousSpace Empty :=
      TopologyByExample.PolishSpaces.homogeneous_of_isEmpty
    have i_1 : (TopologyByExample.HomogeneousSpace Empty) →
      TopologyByExample.FinitelyManyOrbitsSpace Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.homogeneous_finitelyManyOrbits :
        TopologyByExample.FinitelyManyOrbitsSpace Empty)
    have v_finitely_many_orbits : TopologyByExample.FinitelyManyOrbitsSpace Empty := (i_1
      v_homogeneous)
    exact v_finitely_many_orbits
  have s2 : TopologyByExample.FinitelyManyOrbitsSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.FinitelyManyOrbitsSpace Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_finitelyManyOrbitsSpace :
        TopologyByExample.FinitelyManyOrbitsSpace Unit)
    have v_finitely_many_orbits : TopologyByExample.FinitelyManyOrbitsSpace Unit := (i_1
      v_subsingleton)
    exact v_finitely_many_orbits
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.finitelyManyOrbitsSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.finitelyManyOrbitsSpace_iff h.some).2 s2
private theorem clause820 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule820 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies820 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨59, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause820 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule821 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    FirstCountableTopology X := by
  have s1 : FirstCountableTopology Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → FirstCountableTopology Empty := by
      intro h1
      exact (inferInstance : FirstCountableTopology Empty)
    have v_first_countable : FirstCountableTopology Empty := (i_2 v_second_countable)
    exact v_first_countable
  have s2 : FirstCountableTopology Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → FirstCountableTopology Unit := by
      intro h1
      exact (inferInstance : FirstCountableTopology Unit)
    have v_first_countable : FirstCountableTopology Unit := (i_2 v_second_countable)
    exact v_first_countable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.firstCountableTopology_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.firstCountableTopology_iff h.some).2 s2
private theorem clause821 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (FirstCountableTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule821 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies821 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause821 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule822 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    FrechetUrysohnSpace X := by
  have s1 : FrechetUrysohnSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → FirstCountableTopology Empty := by
      intro h1
      exact (inferInstance : FirstCountableTopology Empty)
    have v_first_countable : FirstCountableTopology Empty := (i_2 v_second_countable)
    have i_3 : (FirstCountableTopology Empty) → FrechetUrysohnSpace Empty := by
      intro h1
      exact (inferInstance : FrechetUrysohnSpace Empty)
    have v_frechet_urysohn : FrechetUrysohnSpace Empty := (i_3 v_first_countable)
    exact v_frechet_urysohn
  have s2 : FrechetUrysohnSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → FirstCountableTopology Unit := by
      intro h1
      exact (inferInstance : FirstCountableTopology Unit)
    have v_first_countable : FirstCountableTopology Unit := (i_2 v_second_countable)
    have i_3 : (FirstCountableTopology Unit) → FrechetUrysohnSpace Unit := by
      intro h1
      exact (inferInstance : FrechetUrysohnSpace Unit)
    have v_frechet_urysohn : FrechetUrysohnSpace Unit := (i_3 v_first_countable)
    exact v_frechet_urysohn
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.frechetUrysohnSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.frechetUrysohnSpace_iff h.some).2 s2
private theorem clause822 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (FrechetUrysohnSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule822 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies822 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨62, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause822 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule823 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FullyT4Space X ∧ T1Space X := by
  have s1 : TopologyByExample.FullyT4Space Empty ∧ T1Space Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.FullyT4Space Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.FullyT4Space Empty)
    have v_fully_t4 : TopologyByExample.FullyT4Space Empty := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_3 v_cw_complex)
    have i_4 : (T2Space Empty) → T1Space Empty := by
      intro h1
      exact (inferInstance : T1Space Empty)
    have v_t1 : T1Space Empty := (i_4 v_t2)
    have i_5 : (TopologyByExample.FullyT4Space Empty) → (T1Space Empty) →
      TopologyByExample.FullyT4Space Empty ∧ T1Space Empty := by
      intro h1 h2
      exact (TopologyByExample.fullyNormalSpace_of_fullyT4Space_of_t1Space :
        TopologyByExample.FullyT4Space Empty ∧ T1Space Empty)
    have v_fully_normal : TopologyByExample.FullyT4Space Empty ∧ T1Space Empty := (i_5 v_fully_t4
      v_t1)
    exact v_fully_normal
  have s2 : TopologyByExample.FullyT4Space Unit ∧ T1Space Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.FullyT4Space Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.FullyT4Space Unit)
    have v_fully_t4 : TopologyByExample.FullyT4Space Unit := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_3 v_cw_complex)
    have i_4 : (T2Space Unit) → T1Space Unit := by
      intro h1
      exact (inferInstance : T1Space Unit)
    have v_t1 : T1Space Unit := (i_4 v_t2)
    have i_5 : (TopologyByExample.FullyT4Space Unit) → (T1Space Unit) →
      TopologyByExample.FullyT4Space Unit ∧ T1Space Unit := by
      intro h1 h2
      exact (TopologyByExample.fullyNormalSpace_of_fullyT4Space_of_t1Space :
        TopologyByExample.FullyT4Space Unit ∧ T1Space Unit)
    have v_fully_normal : TopologyByExample.FullyT4Space Unit ∧ T1Space Unit := (i_5 v_fully_t4
      v_t1)
    exact v_fully_normal
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.fullyNormalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.fullyNormalSpace_iff h.some).2 s2
private theorem clause823 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FullyT4Space X ∧ T1Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule823 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies823 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨63, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause823 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule824 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FullyT4Space X := by
  have s1 : TopologyByExample.FullyT4Space Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.FullyT4Space Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.FullyT4Space Empty)
    have v_fully_t4 : TopologyByExample.FullyT4Space Empty := (i_2 v_discrete)
    exact v_fully_t4
  have s2 : TopologyByExample.FullyT4Space Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.FullyT4Space Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.FullyT4Space Unit)
    have v_fully_t4 : TopologyByExample.FullyT4Space Unit := (i_2 v_discrete)
    exact v_fully_t4
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.fullyT4Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.fullyT4Space_iff h.some).2 s2
private theorem clause824 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FullyT4Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule824 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies824 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause824 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule825 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FunctionallyHausdorffSpace X := by
  have s1 : TopologyByExample.FunctionallyHausdorffSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_1 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_2 : (TopologyByExample.RigidSpace Empty) → T0Space Empty := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Empty)
    have v_t0 : T0Space Empty := (i_2 v_rigid)
    have i_3 : (ZeroDimensionalSpace Empty) → (T0Space Empty) → TotallySeparatedSpace Empty := by
      intro h1 h2
      exact (inferInstance : TotallySeparatedSpace Empty)
    have v_totally_separated : TotallySeparatedSpace Empty := (i_3 v_zero_dimensional v_t0)
    have i_4 : (TotallySeparatedSpace Empty) → TopologyByExample.FunctionallyHausdorffSpace Empty
      := by
      intro h1
      exact (inferInstance : TopologyByExample.FunctionallyHausdorffSpace Empty)
    have v_functionally_hausdorff : TopologyByExample.FunctionallyHausdorffSpace Empty := (i_4
      v_totally_separated)
    exact v_functionally_hausdorff
  have s2 : TopologyByExample.FunctionallyHausdorffSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ZeroDimensionalSpace Unit := by
      intro h1
      exact (inferInstance : ZeroDimensionalSpace Unit)
    have v_zero_dimensional : ZeroDimensionalSpace Unit := (i_2 v_discrete)
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_3 : (TopologyByExample.RigidSpace Unit) → T0Space Unit := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Unit)
    have v_t0 : T0Space Unit := (i_3 v_rigid)
    have i_4 : (ZeroDimensionalSpace Unit) → (T0Space Unit) → TotallySeparatedSpace Unit := by
      intro h1 h2
      exact (inferInstance : TotallySeparatedSpace Unit)
    have v_totally_separated : TotallySeparatedSpace Unit := (i_4 v_zero_dimensional v_t0)
    have i_5 : (TotallySeparatedSpace Unit) → TopologyByExample.FunctionallyHausdorffSpace Unit :=
      by
      intro h1
      exact (inferInstance : TopologyByExample.FunctionallyHausdorffSpace Unit)
    have v_functionally_hausdorff : TopologyByExample.FunctionallyHausdorffSpace Unit := (i_5
      v_totally_separated)
    exact v_functionally_hausdorff
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.functionallyHausdorffSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.functionallyHausdorffSpace_iff h.some).2 s2
private theorem clause825 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.FunctionallyHausdorffSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule825 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies825 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause825 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule826 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.HasCountableDispersionSet X := by
  have s1 : TopologyByExample.HasCountableDispersionSet Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      TopologyByExample.HasCountableDispersionSet Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_hasCountableDispersionSet :
        TopologyByExample.HasCountableDispersionSet Empty)
    have v_has_countable_dispersion_set : TopologyByExample.HasCountableDispersionSet Empty := (i_1
      v_embeddable_in_real_line)
    exact v_has_countable_dispersion_set
  have s2 : TopologyByExample.HasCountableDispersionSet Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) →
      TopologyByExample.HasCountableDispersionSet Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_hasCountableDispersionSet :
        TopologyByExample.HasCountableDispersionSet Unit)
    have v_has_countable_dispersion_set : TopologyByExample.HasCountableDispersionSet Unit := (i_1
      v_embeddable_in_real_line)
    exact v_has_countable_dispersion_set
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.hasCountableDispersionSet_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.hasCountableDispersionSet_iff h.some).2 s2
private theorem clause826 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule826 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies826 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨68, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause826 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule827 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) := by
  have s1 : ¬(TopologyByExample.HasNontrivialConvergentSequence Empty) := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → ¬(TopologyByExample.HasNontrivialConvergentSequence Empty) := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.finite_not_hasNontrivialConvergentSequence :
        ¬(TopologyByExample.HasNontrivialConvergentSequence Empty))
    have v_has_nontrivial_convergent_sequence : ¬(TopologyByExample.HasNontrivialConvergentSequence
      Empty) := (i_2 v_finite)
    exact v_has_nontrivial_convergent_sequence
  have s2 : ¬(TopologyByExample.HasNontrivialConvergentSequence Unit) := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → ¬(TopologyByExample.HasNontrivialConvergentSequence Unit) := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.finite_not_hasNontrivialConvergentSequence :
        ¬(TopologyByExample.HasNontrivialConvergentSequence Unit))
    have v_has_nontrivial_convergent_sequence : ¬(TopologyByExample.HasNontrivialConvergentSequence
      Unit) := (i_2 v_finite)
    exact v_has_nontrivial_convergent_sequence
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact fun hx ↦ s1 ((TopologyByExample.Homeomorph.hasNontrivialConvergentSequence_iff h.some).1
    hx)
  · exact fun hx ↦ s2 ((TopologyByExample.Homeomorph.hasNontrivialConvergentSequence_iff h.some).1
    hx)
private theorem clause827 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule827 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies827 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨71, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause827 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule828 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.HereditarilyConnectedSpace X := by
  have s1 : TopologyByExample.HereditarilyConnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → PreirreducibleSpace Empty := by
      intro h1
      exact (TopologyByExample.preirreducibleSpace_of_indiscreteTopology : PreirreducibleSpace
        Empty)
    have v_hyperconnected : PreirreducibleSpace Empty := (i_2 v_indiscrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_3 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_4 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_4 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_5 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_5 v_locally_connected
      v_zero_dimensional)
    have i_6 : (PerfectlyNormalSpace Empty) → CompletelyNormalSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Empty)
    have v_completely_normal : CompletelyNormalSpace Empty := (i_6 v_perfectly_normal)
    have i_7 : (PreirreducibleSpace Empty) → (CompletelyNormalSpace Empty) →
      TopologyByExample.HereditarilyConnectedSpace Empty := by
      intro h1 h2
      exact
        (hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace
        : TopologyByExample.HereditarilyConnectedSpace Empty)
    have v_hereditarily_connected : TopologyByExample.HereditarilyConnectedSpace Empty := (i_7
      v_hyperconnected v_completely_normal)
    exact v_hereditarily_connected
  have s2 : TopologyByExample.HereditarilyConnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → PreirreducibleSpace Unit := by
      intro h1
      exact (TopologyByExample.preirreducibleSpace_of_indiscreteTopology : PreirreducibleSpace Unit)
    have v_hyperconnected : PreirreducibleSpace Unit := (i_2 v_indiscrete)
    have i_3 : (IndiscreteTopology Unit) → PerfectlyNormalSpace Unit := by
      intro h1
      exact (TopologyByExample.IndiscreteTopology.perfectlyNormalSpace : PerfectlyNormalSpace Unit)
    have v_perfectly_normal : PerfectlyNormalSpace Unit := (i_3 v_indiscrete)
    have i_4 : (PerfectlyNormalSpace Unit) → CompletelyNormalSpace Unit := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Unit)
    have v_completely_normal : CompletelyNormalSpace Unit := (i_4 v_perfectly_normal)
    have i_5 : (PreirreducibleSpace Unit) → (CompletelyNormalSpace Unit) →
      TopologyByExample.HereditarilyConnectedSpace Unit := by
      intro h1 h2
      exact
        (hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace
        : TopologyByExample.HereditarilyConnectedSpace Unit)
    have v_hereditarily_connected : TopologyByExample.HereditarilyConnectedSpace Unit := (i_5
      v_hyperconnected v_completely_normal)
    exact v_hereditarily_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.hereditarilyConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.hereditarilyConnectedSpace_iff h.some).2 s2
private theorem clause828 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HereditarilyConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule828 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies828 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨72, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause828 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule829 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    HereditarilyLindelofSpace X := by
  have s1 : HereditarilyLindelofSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → HereditarilyLindelofSpace Empty := by
      intro h1
      exact (inferInstance : HereditarilyLindelofSpace Empty)
    have v_hereditarily_lindelof : HereditarilyLindelofSpace Empty := (i_2 v_second_countable)
    exact v_hereditarily_lindelof
  have s2 : HereditarilyLindelofSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → HereditarilyLindelofSpace Unit := by
      intro h1
      exact (inferInstance : HereditarilyLindelofSpace Unit)
    have v_hereditarily_lindelof : HereditarilyLindelofSpace Unit := (i_2 v_second_countable)
    exact v_hereditarily_lindelof
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.hereditarilyLindelofSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.hereditarilyLindelofSpace_iff h.some).2 s2
private theorem clause829 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (HereditarilyLindelofSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule829 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies829 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨73, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause829 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule830 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.HereditarilyParacompactSpace X := by
  have s1 : TopologyByExample.HereditarilyParacompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → TopologyByExample.HereditarilyParacompactSpace Empty := by
      intro h1
      exact (TopologyByExample.finite_hereditarilyParacompactSpace :
        TopologyByExample.HereditarilyParacompactSpace Empty)
    have v_hereditarily_paracompact : TopologyByExample.HereditarilyParacompactSpace Empty := (i_2
      v_finite)
    exact v_hereditarily_paracompact
  have s2 : TopologyByExample.HereditarilyParacompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → TopologyByExample.HereditarilyParacompactSpace Unit := by
      intro h1
      exact (TopologyByExample.finite_hereditarilyParacompactSpace :
        TopologyByExample.HereditarilyParacompactSpace Unit)
    have v_hereditarily_paracompact : TopologyByExample.HereditarilyParacompactSpace Unit := (i_2
      v_finite)
    exact v_hereditarily_paracompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.hereditarilyParacompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.hereditarilyParacompactSpace_iff h.some).2 s2
private theorem clause830 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HereditarilyParacompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule830 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies830 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨74, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause830 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule831 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.HereditarilySeparableSpace X := by
  have s1 : TopologyByExample.HereditarilySeparableSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologyByExample.HereditarilySeparableSpace Empty
      := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_hereditarilySeparable :
        TopologyByExample.HereditarilySeparableSpace Empty)
    have v_hereditarily_separable : TopologyByExample.HereditarilySeparableSpace Empty := (i_2
      v_second_countable)
    exact v_hereditarily_separable
  have s2 : TopologyByExample.HereditarilySeparableSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologyByExample.HereditarilySeparableSpace Unit
      := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_hereditarilySeparable :
        TopologyByExample.HereditarilySeparableSpace Unit)
    have v_hereditarily_separable : TopologyByExample.HereditarilySeparableSpace Unit := (i_2
      v_second_countable)
    exact v_hereditarily_separable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.hereditarilySeparableSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.hereditarilySeparableSpace_iff h.some).2 s2
private theorem clause831 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HereditarilySeparableSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule831 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies831 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨75, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause831 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule832 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.HomogeneousSpace X := by
  have s1 : TopologyByExample.HomogeneousSpace Empty := by
    have v_homogeneous : TopologyByExample.HomogeneousSpace Empty :=
      TopologyByExample.PolishSpaces.homogeneous_of_isEmpty
    exact v_homogeneous
  have s2 : TopologyByExample.HomogeneousSpace Unit := by
    have v_admits_topological_group_structure : TopologyByExample.AdmitsTopologicalGroupStructure
      Unit := TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_of_unique
    have i_1 : (TopologyByExample.AdmitsTopologicalGroupStructure Unit) →
      TopologyByExample.BihomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_bihomogeneous :
        TopologyByExample.BihomogeneousSpace Unit)
    have v_bihomogeneous : TopologyByExample.BihomogeneousSpace Unit := (i_1
      v_admits_topological_group_structure)
    have i_2 : (TopologyByExample.BihomogeneousSpace Unit) → TopologyByExample.HomogeneousSpace
      Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.bihomogeneous_homogeneous :
        TopologyByExample.HomogeneousSpace Unit)
    have v_homogeneous : TopologyByExample.HomogeneousSpace Unit := (i_2 v_bihomogeneous)
    exact v_homogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.homogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.homogeneousSpace_iff h.some).2 s2
private theorem clause832 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.HomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule832 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies832 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause832 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule833 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    PreirreducibleSpace X := by
  have s1 : PreirreducibleSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → PreirreducibleSpace Empty := by
      intro h1
      exact (TopologyByExample.preirreducibleSpace_of_indiscreteTopology : PreirreducibleSpace
        Empty)
    have v_hyperconnected : PreirreducibleSpace Empty := (i_2 v_indiscrete)
    exact v_hyperconnected
  have s2 : PreirreducibleSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → PreirreducibleSpace Unit := by
      intro h1
      exact (TopologyByExample.preirreducibleSpace_of_indiscreteTopology : PreirreducibleSpace Unit)
    have v_hyperconnected : PreirreducibleSpace Unit := (i_2 v_indiscrete)
    exact v_hyperconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.preirreducibleSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.preirreducibleSpace_iff h.some).2 s2
private theorem clause833 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (PreirreducibleSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule833 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies833 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause833 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule834 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    IndiscreteTopology X := by
  have s1 : IndiscreteTopology Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    exact v_indiscrete
  have s2 : IndiscreteTopology Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    exact v_indiscrete
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.indiscreteTopology_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.indiscreteTopology_iff h.some).2 s2
private theorem clause834 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (IndiscreteTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule834 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies834 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨79, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause834 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule835 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.KCSpace X := by
  have s1 : TopologyByExample.KCSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have i_2 : (T2Space Empty) → TopologyByExample.KCSpace Empty := by
      intro h1
      exact (TopologyByExample.kcSpace_of_t2Space : TopologyByExample.KCSpace Empty)
    have v_kc_space : TopologyByExample.KCSpace Empty := (i_2 v_t2)
    exact v_kc_space
  have s2 : TopologyByExample.KCSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have i_2 : (T2Space Unit) → TopologyByExample.KCSpace Unit := by
      intro h1
      exact (TopologyByExample.kcSpace_of_t2Space : TopologyByExample.KCSpace Unit)
    have v_kc_space : TopologyByExample.KCSpace Unit := (i_2 v_t2)
    exact v_kc_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.kcSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.kcSpace_iff h.some).2 s2
private theorem clause835 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.KCSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule835 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies835 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨80, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause835 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule836 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
  have s1 : ∀ s : Set Empty, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → TopologyByExample.UltraconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.UltraconnectedSpace Empty)
    have v_ultraconnected : TopologyByExample.UltraconnectedSpace Empty := (i_2 v_indiscrete)
    have i_3 : (TopologyByExample.UltraconnectedSpace Empty) → ∀ s : Set Empty, s.Infinite → ∃ x,
      AccPt x (𝓟 s) := by
      intro h1
      exact (TopologyByExample.limitPointCompact_of_ultraconnectedSpace : ∀ s : Set Empty,
        s.Infinite → ∃ x, AccPt x (𝓟 s))
    have v_limit_point_compact : ∀ s : Set Empty, s.Infinite → ∃ x, AccPt x (𝓟 s) := (i_3
      v_ultraconnected)
    exact v_limit_point_compact
  have s2 : ∀ s : Set Unit, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → CountablyCompactSpace Unit := by
      intro h1
      exact (inferInstance : CountablyCompactSpace Unit)
    have v_countably_compact : CountablyCompactSpace Unit := (i_2 v_compact)
    have i_3 : (CountablyCompactSpace Unit) → ∀ s : Set Unit, s.Infinite → ∃ x, AccPt x (𝓟 s) := by
      intro h1
      exact (TopologyByExample.limitPointCompact_of_countablyCompactSpace : ∀ s : Set Unit,
        s.Infinite → ∃ x, AccPt x (𝓟 s))
    have v_limit_point_compact : ∀ s : Set Unit, s.Infinite → ∃ x, AccPt x (𝓟 s) := (i_3
      v_countably_compact)
    exact v_limit_point_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.limitPointCompact_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.limitPointCompact_iff h.some).2 s2
private theorem clause836 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (∀ s : Set X,
    s.Infinite → ∃ x, AccPt x (𝓟 s)) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule836 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies836 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨81, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause836 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule837 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    LindelofSpace X := by
  have s1 : LindelofSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → LindelofSpace Empty := by
      intro h1
      exact (inferInstance : LindelofSpace Empty)
    have v_lindelof : LindelofSpace Empty := (i_2 v_second_countable)
    exact v_lindelof
  have s2 : LindelofSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → LindelofSpace Unit := by
      intro h1
      exact (inferInstance : LindelofSpace Unit)
    have v_lindelof : LindelofSpace Unit := (i_2 v_second_countable)
    exact v_lindelof
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.lindelofSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.lindelofSpace_iff h.some).2 s2
private theorem clause837 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (LindelofSpace
    X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule837 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies837 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause837 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule838 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder := by
  have s1 : ∃ o : LinearOrder Empty, @OrderTopology Empty _ o.toPreorder := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → ∃ o : LinearOrder Empty, @OrderTopology Empty _
      o.toPreorder := by
      intro h1
      exact (TopologyByExample.discrete_linearlyOrderable : ∃ o : LinearOrder Empty, @OrderTopology
        Empty _ o.toPreorder)
    have v_linearly_orderable : ∃ o : LinearOrder Empty, @OrderTopology Empty _ o.toPreorder :=
      (i_2 v_discrete)
    exact v_linearly_orderable
  have s2 : ∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder
      := by
      intro h1
      exact (TopologyByExample.discrete_linearlyOrderable : ∃ o : LinearOrder Unit, @OrderTopology
        Unit _ o.toPreorder)
    have v_linearly_orderable : ∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder := (i_2
      v_discrete)
    exact v_linearly_orderable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.linearlyOrderable_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.linearlyOrderable_iff h.some).2 s2
private theorem clause838 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule838 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies838 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause838 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule839 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.LocallyArcConnectedSpace X := by
  have s1 : TopologyByExample.LocallyArcConnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.LocallyArcConnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.LocallyArcConnectedSpace Empty)
    have v_locally_arc_connected : TopologyByExample.LocallyArcConnectedSpace Empty := (i_2
      v_discrete)
    exact v_locally_arc_connected
  have s2 : TopologyByExample.LocallyArcConnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.LocallyArcConnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.LocallyArcConnectedSpace Unit)
    have v_locally_arc_connected : TopologyByExample.LocallyArcConnectedSpace Unit := (i_2
      v_discrete)
    exact v_locally_arc_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.locallyArcConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.locallyArcConnectedSpace_iff h.some).2 s2
private theorem clause839 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.LocallyArcConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule839 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies839 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨84, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause839 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule840 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    LocallyCompactSpace X := by
  have s1 : LocallyCompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_2 : (LocallyConnectedSpace Empty) → (TopologyByExample.EmbeddableInRealLine Empty) →
      LocallyCompactSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.locallyConnected_embeddableInRealLine_locallyCompact :
        LocallyCompactSpace Empty)
    have v_locally_compact : LocallyCompactSpace Empty := (i_2 v_locally_connected
      v_embeddable_in_real_line)
    exact v_locally_compact
  have s2 : LocallyCompactSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → (CompactSpace Unit) → LocallyCompactSpace
      Unit := by
      intro h1 h2
      exact (TopologyByExample.CWComplexes.cw_compact_locallyCompact : LocallyCompactSpace Unit)
    have v_locally_compact : LocallyCompactSpace Unit := (i_2 v_cw_complex v_compact)
    exact v_locally_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.locallyCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.locallyCompactSpace_iff h.some).2 s2
private theorem clause840 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (LocallyCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule840 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies840 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause840 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule841 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    LocallyConnectedSpace X := by
  have s1 : LocallyConnectedSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    exact v_locally_connected
  have s2 : LocallyConnectedSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → LocallyConnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Unit)
    have v_locally_connected : LocallyConnectedSpace Unit := (i_1 v_cw_complex)
    exact v_locally_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.locallyConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.locallyConnectedSpace_iff h.some).2 s2
private theorem clause841 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (LocallyConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule841 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies841 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause841 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule842 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    LocallyPathConnectedSpace X := by
  have s1 : LocallyPathConnectedSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyPathConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyPathConnected : LocallyPathConnectedSpace
        Empty)
    have v_locally_path_connected : LocallyPathConnectedSpace Empty := (i_1 v_cw_complex)
    exact v_locally_path_connected
  have s2 : LocallyPathConnectedSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → LocallyPathConnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyPathConnected : LocallyPathConnectedSpace Unit)
    have v_locally_path_connected : LocallyPathConnectedSpace Unit := (i_1 v_cw_complex)
    exact v_locally_path_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.locallyPathConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.locallyPathConnectedSpace_iff h.some).2 s2
private theorem clause842 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (LocallyPathConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule842 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies842 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause842 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule843 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.LocallyRelativelyCompactSpace X := by
  have s1 : TopologyByExample.LocallyRelativelyCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    have i_3 : (CompactSpace Empty) → TopologyByExample.LocallyRelativelyCompactSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.LocallyRelativelyCompactSpace Empty)
    have v_locally_relatively_compact : TopologyByExample.LocallyRelativelyCompactSpace Empty :=
      (i_3 v_compact)
    exact v_locally_relatively_compact
  have s2 : TopologyByExample.LocallyRelativelyCompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → TopologyByExample.LocallyRelativelyCompactSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.LocallyRelativelyCompactSpace Unit)
    have v_locally_relatively_compact : TopologyByExample.LocallyRelativelyCompactSpace Unit :=
      (i_2 v_compact)
    exact v_locally_relatively_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.locallyRelativelyCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.locallyRelativelyCompactSpace_iff h.some).2 s2
private theorem clause843 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.LocallyRelativelyCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule843 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies843 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨88, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause843 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule844 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.MetacompactSpace X := by
  have s1 : TopologyByExample.MetacompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → ParacompactSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace :
        ParacompactSpace Empty)
    have v_paracompact : ParacompactSpace Empty := (i_3 v_locally_connected v_zero_dimensional)
    have i_4 : (ParacompactSpace Empty) → TopologyByExample.MetacompactSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.MetacompactSpace Empty)
    have v_metacompact : TopologyByExample.MetacompactSpace Empty := (i_4 v_paracompact)
    exact v_metacompact
  have s2 : TopologyByExample.MetacompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → ParacompactSpace Unit := by
      intro h1
      exact (TopologyByExample.paracompactSpace_of_compactSpace : ParacompactSpace Unit)
    have v_paracompact : ParacompactSpace Unit := (i_2 v_compact)
    have i_3 : (ParacompactSpace Unit) → TopologyByExample.MetacompactSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.MetacompactSpace Unit)
    have v_metacompact : TopologyByExample.MetacompactSpace Unit := (i_3 v_paracompact)
    exact v_metacompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.metacompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.metacompactSpace_iff h.some).2 s2
private theorem clause844 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.MetacompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule844 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies844 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨89, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause844 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule845 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologicalSpace.MetrizableSpace X := by
  have s1 : TopologicalSpace.MetrizableSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologicalSpace.MetrizableSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Empty)
    have v_metrizable : TopologicalSpace.MetrizableSpace Empty := (i_2 v_discrete)
    exact v_metrizable
  have s2 : TopologicalSpace.MetrizableSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.MetrizableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Unit)
    have v_metrizable : TopologicalSpace.MetrizableSpace Unit := (i_2 v_discrete)
    exact v_metrizable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.metrizableSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.metrizableSpace_iff h.some).2 s2
private theorem clause845 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule845 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies845 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause845 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule846 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologicalSpace.NoetherianSpace X := by
  have s1 : TopologicalSpace.NoetherianSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → TopologicalSpace.NoetherianSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.NoetherianSpace Empty)
    have v_noetherian : TopologicalSpace.NoetherianSpace Empty := (i_2 v_finite)
    exact v_noetherian
  have s2 : TopologicalSpace.NoetherianSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → TopologicalSpace.NoetherianSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.NoetherianSpace Unit)
    have v_noetherian : TopologicalSpace.NoetherianSpace Unit := (i_2 v_finite)
    exact v_noetherian
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.noetherianSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.noetherianSpace_iff h.some).2 s2
private theorem clause846 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologicalSpace.NoetherianSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule846 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies846 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨91, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause846 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule847 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    NormalSpace X := by
  have s1 : NormalSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → TopologyByExample.UltraconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.UltraconnectedSpace Empty)
    have v_ultraconnected : TopologyByExample.UltraconnectedSpace Empty := (i_2 v_indiscrete)
    have i_3 : (TopologyByExample.UltraconnectedSpace Empty) → NormalSpace Empty := by
      intro h1
      exact (inferInstance : NormalSpace Empty)
    have v_normal : NormalSpace Empty := (i_3 v_ultraconnected)
    exact v_normal
  have s2 : NormalSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (CompactSpace Unit) → (T2Space Unit) → NormalSpace Unit := by
      intro h1 h2
      exact (inferInstance : NormalSpace Unit)
    have v_normal : NormalSpace Unit := (i_3 v_compact v_t2)
    exact v_normal
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.normalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.normalSpace_iff h.some).2 s2
private theorem clause847 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (NormalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule847 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies847 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause847 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule848 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.OpenOrbitsSpace X := by
  have s1 : TopologyByExample.OpenOrbitsSpace Empty := by
    have v_homogeneous : TopologyByExample.HomogeneousSpace Empty :=
      TopologyByExample.PolishSpaces.homogeneous_of_isEmpty
    have i_1 : (TopologyByExample.HomogeneousSpace Empty) → TopologyByExample.OpenOrbitsSpace Empty
      := by
      intro h1
      exact (TopologyByExample.HomeoGroups.homogeneous_openOrbits :
        TopologyByExample.OpenOrbitsSpace Empty)
    have v_open_orbits : TopologyByExample.OpenOrbitsSpace Empty := (i_1 v_homogeneous)
    exact v_open_orbits
  have s2 : TopologyByExample.OpenOrbitsSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.OpenOrbitsSpace Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_openOrbitsSpace :
        TopologyByExample.OpenOrbitsSpace Unit)
    have v_open_orbits : TopologyByExample.OpenOrbitsSpace Unit := (i_1 v_subsingleton)
    exact v_open_orbits
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.openOrbitsSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.openOrbitsSpace_iff h.some).2 s2
private theorem clause848 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.OpenOrbitsSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule848 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies848 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause848 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule849 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.PSpace X := by
  have s1 : TopologyByExample.PSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.PSpace Empty := by
      intro h1
      exact (TopologyByExample.DiscreteTopology.pSpace : TopologyByExample.PSpace Empty)
    have v_p_space : TopologyByExample.PSpace Empty := (i_2 v_discrete)
    exact v_p_space
  have s2 : TopologyByExample.PSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.PSpace Unit := by
      intro h1
      exact (TopologyByExample.DiscreteTopology.pSpace : TopologyByExample.PSpace Unit)
    have v_p_space : TopologyByExample.PSpace Unit := (i_2 v_discrete)
    exact v_p_space
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.pSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.pSpace_iff h.some).2 s2
private theorem clause849 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.PSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule849 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies849 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨96, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause849 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule850 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ParacompactSpace X := by
  have s1 : ParacompactSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → ParacompactSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace :
        ParacompactSpace Empty)
    have v_paracompact : ParacompactSpace Empty := (i_3 v_locally_connected v_zero_dimensional)
    exact v_paracompact
  have s2 : ParacompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → ParacompactSpace Unit := by
      intro h1
      exact (TopologyByExample.paracompactSpace_of_compactSpace : ParacompactSpace Unit)
    have v_paracompact : ParacompactSpace Unit := (i_2 v_compact)
    exact v_paracompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.paracompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.paracompactSpace_iff h.some).2 s2
private theorem clause850 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (ParacompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule850 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies850 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause850 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule851 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.PathPreconnectedSpace X := by
  have s1 : TopologyByExample.PathPreconnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.ArcConnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.ArcConnectedSpace Empty)
    have v_arc_connected : TopologyByExample.ArcConnectedSpace Empty := (i_1 v_subsingleton)
    have i_2 : (TopologyByExample.ArcConnectedSpace Empty) →
      TopologyByExample.PathPreconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.PathPreconnectedSpace Empty)
    have v_path_connected : TopologyByExample.PathPreconnectedSpace Empty := (i_2 v_arc_connected)
    exact v_path_connected
  have s2 : TopologyByExample.PathPreconnectedSpace Unit := by
    have v_contractible : ContractibleSpace Unit := TopologyByExample.PolishSpaces.unit_contractible
    have i_1 : (ContractibleSpace Unit) → TopologyByExample.PathPreconnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.contractible_pathPreconnected :
        TopologyByExample.PathPreconnectedSpace Unit)
    have v_path_connected : TopologyByExample.PathPreconnectedSpace Unit := (i_1 v_contractible)
    exact v_path_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.pathPreconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.pathPreconnectedSpace_iff h.some).2 s2
private theorem clause851 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.PathPreconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule851 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies851 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause851 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule852 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    PerfectlyNormalSpace X := by
  have s1 : PerfectlyNormalSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_1 v_cw_complex)
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_2 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_2 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_3 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_3 v_locally_connected
      v_zero_dimensional)
    exact v_perfectly_normal
  have s2 : PerfectlyNormalSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → PerfectlyNormalSpace Unit := by
      intro h1
      exact (TopologyByExample.IndiscreteTopology.perfectlyNormalSpace : PerfectlyNormalSpace Unit)
    have v_perfectly_normal : PerfectlyNormalSpace Unit := (i_2 v_indiscrete)
    exact v_perfectly_normal
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.perfectlyNormalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.perfectlyNormalSpace_iff h.some).2 s2
private theorem clause852 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (PerfectlyNormalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule852 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies852 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨99, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause852 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule853 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.PseudocompactSpace X := by
  have s1 : TopologyByExample.PseudocompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.BiconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Empty)
    have v_biconnected : TopologyByExample.BiconnectedSpace Empty := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_2 v_cw_complex)
    have i_3 : (TopologyByExample.BiconnectedSpace Empty) → (LocallyConnectedSpace Empty) →
      TopologyByExample.StronglyConnectedSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.stronglyConnectedSpace_of_locallyConnectedSpace_of_biconnectedSpace
        : TopologyByExample.StronglyConnectedSpace Empty)
    have v_strongly_connected : TopologyByExample.StronglyConnectedSpace Empty := (i_3
      v_biconnected v_locally_connected)
    have i_4 : (TopologyByExample.StronglyConnectedSpace Empty) →
      TopologyByExample.PseudocompactSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.PseudocompactSpace Empty)
    have v_pseudocompact : TopologyByExample.PseudocompactSpace Empty := (i_4 v_strongly_connected)
    exact v_pseudocompact
  have s2 : TopologyByExample.PseudocompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → CountablyCompactSpace Unit := by
      intro h1
      exact (inferInstance : CountablyCompactSpace Unit)
    have v_countably_compact : CountablyCompactSpace Unit := (i_2 v_compact)
    have i_3 : (CountablyCompactSpace Unit) → TopologyByExample.PseudocompactSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.PseudocompactSpace Unit)
    have v_pseudocompact : TopologyByExample.PseudocompactSpace Unit := (i_3 v_countably_compact)
    exact v_pseudocompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.pseudocompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.pseudocompactSpace_iff h.some).2 s2
private theorem clause853 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.PseudocompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule853 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies853 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause853 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule854 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.PunctiformSpace X := by
  have s1 : TopologyByExample.PunctiformSpace Empty := by
    have v_punctiform : TopologyByExample.PunctiformSpace Empty :=
      TopologyByExample.PolishSpaces.punctiform_of_isEmpty
    exact v_punctiform
  have s2 : TopologyByExample.PunctiformSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → (¬(TopologyByExample.PunctiformSpace
      Unit)) → ¬(TopologyByExample.RigidSpace Unit) := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_not_punctiform_not_rigid h2 :
        ¬(TopologyByExample.RigidSpace Unit))
    have v_punctiform : TopologyByExample.PunctiformSpace Unit := Classical.byContradiction fun hj
      ↦ (i_1 v_embeddable_in_real_line hj) v_rigid
    exact v_punctiform
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.punctiformSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.punctiformSpace_iff h.some).2 s2
private theorem clause854 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.PunctiformSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule854 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies854 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause854 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule855 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    R0Space X := by
  have s1 : R0Space Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have i_2 : (T2Space Empty) → T1Space Empty := by
      intro h1
      exact (inferInstance : T1Space Empty)
    have v_t1 : T1Space Empty := (i_2 v_t2)
    have i_3 : (T1Space Empty) → R0Space Empty := by
      intro h1
      exact (TopologyByExample.r0Space_of_t1Space : R0Space Empty)
    have v_r0 : R0Space Empty := (i_3 v_t1)
    exact v_r0
  have s2 : R0Space Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have i_2 : (T2Space Unit) → T1Space Unit := by
      intro h1
      exact (inferInstance : T1Space Unit)
    have v_t1 : T1Space Unit := (i_2 v_t2)
    have i_3 : (T1Space Unit) → R0Space Unit := by
      intro h1
      exact (TopologyByExample.r0Space_of_t1Space : R0Space Unit)
    have v_r0 : R0Space Unit := (i_3 v_t1)
    exact v_r0
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.r0Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.r0Space_iff h.some).2 s2
private theorem clause855 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (R0Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule855 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies855 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause855 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule856 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.RadialSpace X := by
  have s1 : TopologyByExample.RadialSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → ∃ o : LinearOrder Empty, @OrderTopology Empty _
      o.toPreorder := by
      intro h1
      exact (TopologyByExample.discrete_linearlyOrderable : ∃ o : LinearOrder Empty, @OrderTopology
        Empty _ o.toPreorder)
    have v_linearly_orderable : ∃ o : LinearOrder Empty, @OrderTopology Empty _ o.toPreorder :=
      (i_2 v_discrete)
    have i_3 : (∃ o : LinearOrder Empty, @OrderTopology Empty _ o.toPreorder) →
      TopologyByExample.RadialSpace Empty := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.linearlyOrderable_radial h1 :
        TopologyByExample.RadialSpace Empty)
    have v_radial : TopologyByExample.RadialSpace Empty := (i_3 v_linearly_orderable)
    exact v_radial
  have s2 : TopologyByExample.RadialSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder
      := by
      intro h1
      exact (TopologyByExample.discrete_linearlyOrderable : ∃ o : LinearOrder Unit, @OrderTopology
        Unit _ o.toPreorder)
    have v_linearly_orderable : ∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder := (i_2
      v_discrete)
    have i_3 : (∃ o : LinearOrder Unit, @OrderTopology Unit _ o.toPreorder) →
      TopologyByExample.RadialSpace Unit := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.linearlyOrderable_radial h1 :
        TopologyByExample.RadialSpace Unit)
    have v_radial : TopologyByExample.RadialSpace Unit := (i_3 v_linearly_orderable)
    exact v_radial
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.radialSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.radialSpace_iff h.some).2 s2
private theorem clause856 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.RadialSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule856 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies856 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨103, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause856 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule857 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.RealcompactSpace X := by
  have s1 : TopologyByExample.RealcompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_3 v_cw_complex)
    have i_4 : (CompactSpace Empty) → (T2Space Empty) → TopologyByExample.RealcompactSpace Empty :=
      by
      intro h1 h2
      exact (TopologyByExample.RealcompactSpace.of_compactSpace :
        TopologyByExample.RealcompactSpace Empty)
    have v_realcompact : TopologyByExample.RealcompactSpace Empty := (i_4 v_compact v_t2)
    exact v_realcompact
  have s2 : TopologyByExample.RealcompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (CompactSpace Unit) → (T2Space Unit) → TopologyByExample.RealcompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.RealcompactSpace.of_compactSpace :
        TopologyByExample.RealcompactSpace Unit)
    have v_realcompact : TopologyByExample.RealcompactSpace Unit := (i_3 v_compact v_t2)
    exact v_realcompact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.realcompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.realcompactSpace_iff h.some).2 s2
private theorem clause857 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.RealcompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule857 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies857 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨105, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause857 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule858 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    RegularSpace X := by
  have s1 : RegularSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_1 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_2 : (ZeroDimensionalSpace Empty) → CompletelyRegularSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyRegularSpace Empty)
    have v_completely_regular : CompletelyRegularSpace Empty := (i_2 v_zero_dimensional)
    have i_3 : (CompletelyRegularSpace Empty) → RegularSpace Empty := by
      intro h1
      exact (inferInstance : RegularSpace Empty)
    have v_regular : RegularSpace Empty := (i_3 v_completely_regular)
    exact v_regular
  have s2 : RegularSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.MetrizableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Unit)
    have v_metrizable : TopologicalSpace.MetrizableSpace Unit := (i_2 v_discrete)
    have i_3 : (TopologicalSpace.MetrizableSpace Unit) → RegularSpace Unit := by
      intro h1
      exact (inferInstance : RegularSpace Unit)
    have v_regular : RegularSpace Unit := (i_3 v_metrizable)
    exact v_regular
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.regularSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.regularSpace_iff h.some).2 s2
private theorem clause858 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (RegularSpace X)
    :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule858 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies858 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause858 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule859 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.RigidSpace X := by
  have s1 : TopologyByExample.RigidSpace Empty := by
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    exact v_rigid
  have s2 : TopologyByExample.RigidSpace Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    exact v_rigid
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.rigidSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.rigidSpace_iff h.some).2 s2
private theorem clause859 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.RigidSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule859 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies859 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause859 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule860 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.ScatteredSpace X := by
  have s1 : TopologyByExample.ScatteredSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologyByExample.ScatteredSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.ScatteredSpace Empty)
    have v_scattered : TopologyByExample.ScatteredSpace Empty := (i_2 v_discrete)
    exact v_scattered
  have s2 : TopologyByExample.ScatteredSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologyByExample.ScatteredSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.ScatteredSpace Unit)
    have v_scattered : TopologyByExample.ScatteredSpace Unit := (i_2 v_discrete)
    exact v_scattered
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.scatteredSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.scatteredSpace_iff h.some).2 s2
private theorem clause860 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.ScatteredSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule860 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies860 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause860 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule861 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.ScottTopologySpace X := by
  have s1 : TopologyByExample.ScottTopologySpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → TopologyByExample.ScottTopologySpace Empty := by
      intro h1
      exact (TopologyByExample.finite_scottTopologySpace : TopologyByExample.ScottTopologySpace
        Empty)
    have v_scott : TopologyByExample.ScottTopologySpace Empty := (i_2 v_finite)
    exact v_scott
  have s2 : TopologyByExample.ScottTopologySpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → Finite Unit := by
      intro h1
      exact (inferInstance : Finite Unit)
    have v_finite : Finite Unit := (i_1 v_subsingleton)
    have i_2 : (Finite Unit) → TopologyByExample.ScottTopologySpace Unit := by
      intro h1
      exact (TopologyByExample.finite_scottTopologySpace : TopologyByExample.ScottTopologySpace
        Unit)
    have v_scott : TopologyByExample.ScottTopologySpace Unit := (i_2 v_finite)
    exact v_scott
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.scottTopologySpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.scottTopologySpace_iff h.some).2 s2
private theorem clause861 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.ScottTopologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule861 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies861 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨109, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause861 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule862 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    SecondCountableTopology X := by
  have s1 : SecondCountableTopology Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    exact v_second_countable
  have s2 : SecondCountableTopology Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    exact v_second_countable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.secondCountableTopology_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.secondCountableTopology_iff h.some).2 s2
private theorem clause862 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (SecondCountableTopology X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule862 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies862 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause862 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule863 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.SemiregularSpace X := by
  have s1 : TopologyByExample.SemiregularSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_1 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_2 : (ZeroDimensionalSpace Empty) → CompletelyRegularSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyRegularSpace Empty)
    have v_completely_regular : CompletelyRegularSpace Empty := (i_2 v_zero_dimensional)
    have i_3 : (CompletelyRegularSpace Empty) → RegularSpace Empty := by
      intro h1
      exact (inferInstance : RegularSpace Empty)
    have v_regular : RegularSpace Empty := (i_3 v_completely_regular)
    have i_4 : (RegularSpace Empty) → TopologyByExample.SemiregularSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.SemiregularSpace Empty)
    have v_semiregular : TopologyByExample.SemiregularSpace Empty := (i_4 v_regular)
    exact v_semiregular
  have s2 : TopologyByExample.SemiregularSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.MetrizableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Unit)
    have v_metrizable : TopologicalSpace.MetrizableSpace Unit := (i_2 v_discrete)
    have i_3 : (TopologicalSpace.MetrizableSpace Unit) → RegularSpace Unit := by
      intro h1
      exact (inferInstance : RegularSpace Unit)
    have v_regular : RegularSpace Unit := (i_3 v_metrizable)
    have i_4 : (RegularSpace Unit) → TopologyByExample.SemiregularSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.SemiregularSpace Unit)
    have v_semiregular : TopologyByExample.SemiregularSpace Unit := (i_4 v_regular)
    exact v_semiregular
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.semiregularSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.semiregularSpace_iff h.some).2 s2
private theorem clause863 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.SemiregularSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule863 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies863 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨112, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause863 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule864 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologicalSpace.SeparableSpace X := by
  have s1 : TopologicalSpace.SeparableSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologicalSpace.SeparableSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Empty)
    have v_separable : TopologicalSpace.SeparableSpace Empty := (i_2 v_second_countable)
    exact v_separable
  have s2 : TopologicalSpace.SeparableSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologicalSpace.SeparableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.SeparableSpace Unit)
    have v_separable : TopologicalSpace.SeparableSpace Unit := (i_2 v_second_countable)
    exact v_separable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.separableSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.separableSpace_iff h.some).2 s2
private theorem clause864 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule864 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies864 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause864 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule865 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    SequentialSpace X := by
  have s1 : SequentialSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → FirstCountableTopology Empty := by
      intro h1
      exact (inferInstance : FirstCountableTopology Empty)
    have v_first_countable : FirstCountableTopology Empty := (i_2 v_second_countable)
    have i_3 : (FirstCountableTopology Empty) → FrechetUrysohnSpace Empty := by
      intro h1
      exact (inferInstance : FrechetUrysohnSpace Empty)
    have v_frechet_urysohn : FrechetUrysohnSpace Empty := (i_3 v_first_countable)
    have i_4 : (FrechetUrysohnSpace Empty) → SequentialSpace Empty := by
      intro h1
      exact (inferInstance : SequentialSpace Empty)
    have v_sequential : SequentialSpace Empty := (i_4 v_frechet_urysohn)
    exact v_sequential
  have s2 : SequentialSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → FirstCountableTopology Unit := by
      intro h1
      exact (inferInstance : FirstCountableTopology Unit)
    have v_first_countable : FirstCountableTopology Unit := (i_2 v_second_countable)
    have i_3 : (FirstCountableTopology Unit) → FrechetUrysohnSpace Unit := by
      intro h1
      exact (inferInstance : FrechetUrysohnSpace Unit)
    have v_frechet_urysohn : FrechetUrysohnSpace Unit := (i_3 v_first_countable)
    have i_4 : (FrechetUrysohnSpace Unit) → SequentialSpace Unit := by
      intro h1
      exact (inferInstance : SequentialSpace Unit)
    have v_sequential : SequentialSpace Unit := (i_4 v_frechet_urysohn)
    exact v_sequential
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.sequentialSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.sequentialSpace_iff h.some).2 s2
private theorem clause865 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (SequentialSpace
    X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule865 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies865 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨114, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause865 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule866 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    SeqCompactSpace X := by
  have s1 : SeqCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → SeqCompactSpace Empty := by
      intro h1
      exact (inferInstance : SeqCompactSpace Empty)
    have v_sequentially_compact : SeqCompactSpace Empty := (i_2 v_indiscrete)
    exact v_sequentially_compact
  have s2 : SeqCompactSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → SeqCompactSpace Unit := by
      intro h1
      exact (inferInstance : SeqCompactSpace Unit)
    have v_sequentially_compact : SeqCompactSpace Unit := (i_2 v_indiscrete)
    exact v_sequentially_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.seqCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.seqCompactSpace_iff h.some).2 s2
private theorem clause866 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (SeqCompactSpace
    X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule866 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies866 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨115, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause866 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule867 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.SequentiallyDiscreteSpace X := by
  have s1 : TopologyByExample.SequentiallyDiscreteSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → ExtremallyDisconnected Empty := by
      intro h1
      exact (inferInstance : ExtremallyDisconnected Empty)
    have v_extremally_disconnected : ExtremallyDisconnected Empty := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_3 v_cw_complex)
    have i_4 : (ExtremallyDisconnected Empty) → (T2Space Empty) →
      TopologyByExample.SequentiallyDiscreteSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.SequentiallyDiscreteSpace.of_extremallyDisconnected :
        TopologyByExample.SequentiallyDiscreteSpace Empty)
    have v_sequentially_discrete : TopologyByExample.SequentiallyDiscreteSpace Empty := (i_4
      v_extremally_disconnected v_t2)
    exact v_sequentially_discrete
  have s2 : TopologyByExample.SequentiallyDiscreteSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ExtremallyDisconnected Unit := by
      intro h1
      exact (inferInstance : ExtremallyDisconnected Unit)
    have v_extremally_disconnected : ExtremallyDisconnected Unit := (i_2 v_discrete)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_3 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_3 v_cw_complex)
    have i_4 : (ExtremallyDisconnected Unit) → (T2Space Unit) →
      TopologyByExample.SequentiallyDiscreteSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.SequentiallyDiscreteSpace.of_extremallyDisconnected :
        TopologyByExample.SequentiallyDiscreteSpace Unit)
    have v_sequentially_discrete : TopologyByExample.SequentiallyDiscreteSpace Unit := (i_4
      v_extremally_disconnected v_t2)
    exact v_sequentially_discrete
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.sequentiallyDiscreteSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.sequentiallyDiscreteSpace_iff h.some).2 s2
private theorem clause867 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.SequentiallyDiscreteSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule867 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies867 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨116, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause867 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule868 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    SigmaCompactSpace X := by
  have s1 : SigmaCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    have i_3 : (CompactSpace Empty) → SigmaCompactSpace Empty := by
      intro h1
      exact (inferInstance : SigmaCompactSpace Empty)
    have v_sigma_compact : SigmaCompactSpace Empty := (i_3 v_compact)
    exact v_sigma_compact
  have s2 : SigmaCompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → SigmaCompactSpace Unit := by
      intro h1
      exact (inferInstance : SigmaCompactSpace Unit)
    have v_sigma_compact : SigmaCompactSpace Unit := (i_2 v_compact)
    exact v_sigma_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.sigmaCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.sigmaCompactSpace_iff h.some).2 s2
private theorem clause868 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (SigmaCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule868 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies868 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause868 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule869 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X := by
  have s1 : SigmaCompactSpace Empty ∧ WeaklyLocallyCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → Finite Empty := by
      intro h1
      exact (inferInstance : Finite Empty)
    have v_finite : Finite Empty := (i_1 v_subsingleton)
    have i_2 : (Finite Empty) → CompactSpace Empty := by
      intro h1
      exact (Finite.compactSpace : CompactSpace Empty)
    have v_compact : CompactSpace Empty := (i_2 v_finite)
    have i_3 : (CompactSpace Empty) → SigmaCompactSpace Empty := by
      intro h1
      exact (inferInstance : SigmaCompactSpace Empty)
    have v_sigma_compact : SigmaCompactSpace Empty := (i_3 v_compact)
    have i_4 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_4 v_subsingleton)
    have i_5 : (DiscreteTopology Empty) → WeaklyLocallyCompactSpace Empty := by
      intro h1
      exact (inferInstance : WeaklyLocallyCompactSpace Empty)
    have v_weakly_locally_compact : WeaklyLocallyCompactSpace Empty := (i_5 v_discrete)
    have i_6 : (SigmaCompactSpace Empty) → (WeaklyLocallyCompactSpace Empty) → SigmaCompactSpace
      Empty ∧ WeaklyLocallyCompactSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.sigmaLocallyCompact_of_sigmaCompactSpace_of_weaklyLocallyCompactSpace :
        SigmaCompactSpace Empty ∧ WeaklyLocallyCompactSpace Empty)
    have v_sigma_locally_compact : SigmaCompactSpace Empty ∧ WeaklyLocallyCompactSpace Empty :=
      (i_6 v_sigma_compact v_weakly_locally_compact)
    exact v_sigma_locally_compact
  have s2 : SigmaCompactSpace Unit ∧ WeaklyLocallyCompactSpace Unit := by
    have v_fixed_point_property : TopologyByExample.FixedPointProperty Unit :=
      TopologyByExample.PolishSpaces.fixedPointProperty_of_unique
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.FixedPointProperty Unit) →
      (TopologyByExample.EmbeddableInRealLine Unit) → CompactSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact :
        CompactSpace Unit)
    have v_compact : CompactSpace Unit := (i_1 v_fixed_point_property v_embeddable_in_real_line)
    have i_2 : (CompactSpace Unit) → SigmaCompactSpace Unit := by
      intro h1
      exact (inferInstance : SigmaCompactSpace Unit)
    have v_sigma_compact : SigmaCompactSpace Unit := (i_2 v_compact)
    have i_3 : (CompactSpace Unit) → WeaklyLocallyCompactSpace Unit := by
      intro h1
      exact (inferInstance : WeaklyLocallyCompactSpace Unit)
    have v_weakly_locally_compact : WeaklyLocallyCompactSpace Unit := (i_3 v_compact)
    have i_4 : (SigmaCompactSpace Unit) → (WeaklyLocallyCompactSpace Unit) → SigmaCompactSpace Unit
      ∧ WeaklyLocallyCompactSpace Unit := by
      intro h1 h2
      exact
        (TopologyByExample.sigmaLocallyCompact_of_sigmaCompactSpace_of_weaklyLocallyCompactSpace :
        SigmaCompactSpace Unit ∧ WeaklyLocallyCompactSpace Unit)
    have v_sigma_locally_compact : SigmaCompactSpace Unit ∧ WeaklyLocallyCompactSpace Unit := (i_4
      v_sigma_compact v_weakly_locally_compact)
    exact v_sigma_locally_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.sigmaLocallyCompact_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.sigmaLocallyCompact_iff h.some).2 s2
private theorem clause869 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule869 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies869 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨118, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause869 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule870 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.SigmaLocallyFiniteBase X := by
  have s1 : TopologyByExample.SigmaLocallyFiniteBase Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologyByExample.SigmaLocallyFiniteBase Empty :=
      by
      intro h1
      exact (inferInstance : TopologyByExample.SigmaLocallyFiniteBase Empty)
    have v_sigma_locally_finite_base : TopologyByExample.SigmaLocallyFiniteBase Empty := (i_2
      v_second_countable)
    exact v_sigma_locally_finite_base
  have s2 : TopologyByExample.SigmaLocallyFiniteBase Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologyByExample.SigmaLocallyFiniteBase Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.SigmaLocallyFiniteBase Unit)
    have v_sigma_locally_finite_base : TopologyByExample.SigmaLocallyFiniteBase Unit := (i_2
      v_second_countable)
    exact v_sigma_locally_finite_base
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.sigmaLocallyFiniteBase_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.sigmaLocallyFiniteBase_iff h.some).2 s2
private theorem clause870 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.SigmaLocallyFiniteBase X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule870 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies870 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause870 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule871 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.SoberSpace X := by
  have s1 : TopologyByExample.SoberSpace Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    have i_2 : (T2Space Empty) → TopologyByExample.SoberSpace Empty := by
      intro h1
      exact (TopologyByExample.soberSpace_of_t2Space : TopologyByExample.SoberSpace Empty)
    have v_sober : TopologyByExample.SoberSpace Empty := (i_2 v_t2)
    exact v_sober
  have s2 : TopologyByExample.SoberSpace Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    have i_2 : (T2Space Unit) → TopologyByExample.SoberSpace Unit := by
      intro h1
      exact (TopologyByExample.soberSpace_of_t2Space : TopologyByExample.SoberSpace Unit)
    have v_sober : TopologyByExample.SoberSpace Unit := (i_2 v_t2)
    exact v_sober
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.soberSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.soberSpace_iff h.some).2 s2
private theorem clause871 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.SoberSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule871 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies871 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause871 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule872 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.StronglyTwoHomogeneousSpace X := by
  have s1 : TopologyByExample.StronglyTwoHomogeneousSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.StronglyTwoHomogeneousSpace Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_stronglyTwoHomogeneousSpace :
        TopologyByExample.StronglyTwoHomogeneousSpace Empty)
    have v_strongly_2_homogeneous : TopologyByExample.StronglyTwoHomogeneousSpace Empty := (i_1
      v_subsingleton)
    exact v_strongly_2_homogeneous
  have s2 : TopologyByExample.StronglyTwoHomogeneousSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.StronglyTwoHomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_stronglyTwoHomogeneousSpace :
        TopologyByExample.StronglyTwoHomogeneousSpace Unit)
    have v_strongly_2_homogeneous : TopologyByExample.StronglyTwoHomogeneousSpace Unit := (i_1
      v_subsingleton)
    exact v_strongly_2_homogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.stronglyTwoHomogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.stronglyTwoHomogeneousSpace_iff h.some).2 s2
private theorem clause872 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.StronglyTwoHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule872 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies872 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨122, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause872 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule873 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.StronglyConnectedSpace X := by
  have s1 : TopologyByExample.StronglyConnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.BiconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Empty)
    have v_biconnected : TopologyByExample.BiconnectedSpace Empty := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_2 v_cw_complex)
    have i_3 : (TopologyByExample.BiconnectedSpace Empty) → (LocallyConnectedSpace Empty) →
      TopologyByExample.StronglyConnectedSpace Empty := by
      intro h1 h2
      exact (TopologyByExample.stronglyConnectedSpace_of_locallyConnectedSpace_of_biconnectedSpace
        : TopologyByExample.StronglyConnectedSpace Empty)
    have v_strongly_connected : TopologyByExample.StronglyConnectedSpace Empty := (i_3
      v_biconnected v_locally_connected)
    exact v_strongly_connected
  have s2 : TopologyByExample.StronglyConnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.BiconnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Unit)
    have v_biconnected : TopologyByExample.BiconnectedSpace Unit := (i_1 v_subsingleton)
    have v_contractible : ContractibleSpace Unit := TopologyByExample.PolishSpaces.unit_contractible
    have i_2 : (ContractibleSpace Unit) → TopologyByExample.PathPreconnectedSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.contractible_pathPreconnected :
        TopologyByExample.PathPreconnectedSpace Unit)
    have v_path_connected : TopologyByExample.PathPreconnectedSpace Unit := (i_2 v_contractible)
    have i_3 : (TopologyByExample.BiconnectedSpace Unit) → (TopologyByExample.PathPreconnectedSpace
      Unit) → TopologyByExample.StronglyConnectedSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.stronglyConnectedSpace_of_pathPreconnectedSpace_of_biconnectedSpace
        : TopologyByExample.StronglyConnectedSpace Unit)
    have v_strongly_connected : TopologyByExample.StronglyConnectedSpace Unit := (i_3 v_biconnected
      v_path_connected)
    exact v_strongly_connected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.stronglyConnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.stronglyConnectedSpace_iff h.some).2 s2
private theorem clause873 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule873 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies873 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨123, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause873 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule874 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.StronglyLocallyHomogeneousSpace X := by
  have s1 : TopologyByExample.StronglyLocallyHomogeneousSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.StronglyLocallyHomogeneousSpace Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_stronglyLocallyHomogeneousSpace :
        TopologyByExample.StronglyLocallyHomogeneousSpace Empty)
    have v_strongly_locally_homogeneous : TopologyByExample.StronglyLocallyHomogeneousSpace Empty
      := (i_1 v_subsingleton)
    exact v_strongly_locally_homogeneous
  have s2 : TopologyByExample.StronglyLocallyHomogeneousSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.StronglyLocallyHomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_stronglyLocallyHomogeneousSpace :
        TopologyByExample.StronglyLocallyHomogeneousSpace Unit)
    have v_strongly_locally_homogeneous : TopologyByExample.StronglyLocallyHomogeneousSpace Unit :=
      (i_1 v_subsingleton)
    exact v_strongly_locally_homogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.stronglyLocallyHomogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.stronglyLocallyHomogeneousSpace_iff h.some).2 s2
private theorem clause874 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.StronglyLocallyHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule874 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies874 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨124, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause874 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
