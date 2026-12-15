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

private theorem rule500 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion h1 h3
private theorem clause500 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨
    (CompletelyNormalSpace X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr (@rule500 X
    ‹TopologicalSpace X› h0 h1 h2)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies500 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause500 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule501 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    Finite X :=
    TopologyByExample.finite_of_not_t1_biconnected_not_dispersion h1 h3
private theorem clause501 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨ (Finite X)
    :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr (@rule501 X
    ‹TopologicalSpace X› h0 h1 h2)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies501 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause501 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule502 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X))
    [LocallyConnectedSpace X] :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_locallyConnected
      h1 h3
private theorem clause502 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨
    ¬(LocallyConnectedSpace X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule502 X ‹TopologicalSpace X› h0 h1 h2 h3))
    Or.inl)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies502 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause502 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule503 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X))
    [LocallyConnectedSpace X] :
    Finite X :=
    TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_locallyConnected h1 h3
private theorem clause503 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨
    ¬(LocallyConnectedSpace X) ∨ (Finite X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em
    (LocallyConnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule503 X ‹TopologicalSpace X› h0 h1 h2 h3))
    Or.inl)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies503 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause503 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule504 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X))
    [TopologyByExample.PathPreconnectedSpace X] :
    CompletelyNormalSpace X :=
    TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_pathConnected h1 h3
private theorem clause504 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ (CompletelyNormalSpace X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.PathPreconnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule504 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies504 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98,
    of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause504 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule505 (X : Type u) [TopologicalSpace X] (h1 : ¬(T1Space X))
    [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X))
    [TopologyByExample.PathPreconnectedSpace X] :
    Finite X :=
    TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_pathConnected h1 h3
private theorem clause505 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasDispersionPoint X) ∨
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ (Finite X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim Or.inl (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.PathPreconnectedSpace X)).elim (fun h3 ↦ Or.inr (@rule505 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)))) Or.inl))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies505 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause505 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule506 (X : Type u) [TopologicalSpace X] (h1 : ∀ s : Set X, s.Countable →
    IsCompact (closure s)) :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_omegaBounded h1
private theorem clause506 (X : Type u) [TopologicalSpace X] : ¬(∀ s : Set X, s.Countable →
    IsCompact (closure s)) ∨ (CountablyCompactSpace X) :=
  (Classical.em (∀ s : Set X, s.Countable → IsCompact (closure s))).elim (fun h0 ↦ Or.inr (@rule506
    X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies506 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨94, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause506 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule507 (X : Type u) [TopologicalSpace X] [TopologyByExample.OpenOrbitsSpace X]
    [CompactSpace X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
    TopologyByExample.HomeoGroups.openOrbits_compact_finitelyManyOrbits
private theorem clause507 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.OpenOrbitsSpace
    X) ∨ ¬(CompactSpace X) ∨ (TopologyByExample.FinitelyManyOrbitsSpace X) :=
  (Classical.em (TopologyByExample.OpenOrbitsSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr (@rule507 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies507 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨95, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause507 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule508 (X : Type u) [TopologicalSpace X] [TopologyByExample.OpenOrbitsSpace X]
    [PreconnectedSpace X] :
    TopologyByExample.HomogeneousSpace X :=
    TopologyByExample.HomeoGroups.openOrbits_connected_homogeneous
private theorem clause508 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.OpenOrbitsSpace
    X) ∨ ¬(PreconnectedSpace X) ∨ (TopologyByExample.HomogeneousSpace X) :=
  (Classical.em (TopologyByExample.OpenOrbitsSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule508 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies508 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨95, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause508 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule509 (X : Type u) [TopologicalSpace X] [TopologyByExample.OpenOrbitsSpace X]
    [TopologyByExample.RigidSpace X] :
    Subsingleton X :=
    TopologyByExample.HomeoGroups.openOrbits_rigid_subsingleton
private theorem clause509 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.OpenOrbitsSpace
    X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.OpenOrbitsSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.RigidSpace X)).elim (fun h1 ↦ Or.inr (@rule509 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies509 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨95, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause509 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule510 (X : Type u) [TopologicalSpace X] [PreirreducibleSpace X] :
    LocallyConnectedSpace X :=
    TopologyByExample.locallyConnectedSpace_of_preirreducibleSpace
private theorem clause510 (X : Type u) [TopologicalSpace X] : ¬(PreirreducibleSpace X) ∨
    (LocallyConnectedSpace X) :=
  (Classical.em (PreirreducibleSpace X)).elim (fun h0 ↦ Or.inr (@rule510 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies510 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause510 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule511 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X]
    [PreconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.PSpace.stronglyConnectedSpace
private theorem clause511 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(PreconnectedSpace X) ∨ (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (PreconnectedSpace X)).elim (fun h1 ↦ Or.inr (@rule511 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies511 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause511 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule512 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [Countable
    X] [T1Space X] :
    DiscreteTopology X :=
    TopologyByExample.PSpace.discreteTopology_of_countable
private theorem clause512 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(Countable X) ∨ ¬(T1Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Countable
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦ Or.inr (@rule512 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies512 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause512 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule513 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X]
    [CountablyCompactSpace X] :
    Finite X :=
    TopologyByExample.PSpace.finite_of_countablyCompactSpace
private theorem clause513 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T1Space X) ∨ ¬(CountablyCompactSpace X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (CountablyCompactSpace X)).elim (fun h2 ↦ Or.inr
    (@rule513 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies513 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause513 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule514 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X]
    [FirstCountableTopology X] [T1Space X] :
    DiscreteTopology X :=
    TopologyByExample.PSpace.discreteTopology
private theorem clause514 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(FirstCountableTopology X) ∨ ¬(T1Space X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (FirstCountableTopology X)).elim (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦
    Or.inr (@rule514 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies514 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause514 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule515 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X]
    [TopologyByExample.FunctionallyHausdorffSpace X] :
    TotallySeparatedSpace X :=
    TopologyByExample.PSpace.totallySeparatedSpace
private theorem clause515 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(TopologyByExample.FunctionallyHausdorffSpace X) ∨ (TotallySeparatedSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FunctionallyHausdorffSpace X)).elim (fun h1 ↦ Or.inr (@rule515 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies515 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause515 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule516 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T2Space X]
    [LindelofSpace X] :
    NormalSpace X :=
    TopologyByExample.PSpace.normalSpace_of_lindelofSpace
private theorem clause516 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T2Space X) ∨ ¬(LindelofSpace X) ∨ (NormalSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (LindelofSpace X)).elim (fun h2 ↦ Or.inr (@rule516 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies516 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨92,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause516 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule517 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T2Space X]
    [LindelofSpace X] :
    RegularSpace X :=
    TopologyByExample.PSpace.regularSpace_of_lindelofSpace
private theorem clause517 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T2Space X) ∨ ¬(LindelofSpace X) ∨ (RegularSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (LindelofSpace X)).elim (fun h2 ↦ Or.inr (@rule517 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies517 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause517 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule518 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X]
    [RegularSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.PSpace.zeroDimensionalSpace
private theorem clause518 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(RegularSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace
    X)).elim (fun h1 ↦ Or.inr (@rule518 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies518 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause518 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule519 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
    TopologyByExample.PSpace.sequentiallyDiscreteSpace
private theorem clause519 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T1Space X) ∨ (TopologyByExample.SequentiallyDiscreteSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr (@rule519 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies519 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause519 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule520 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X] :
    TopologyByExample.AnticompactSpace X :=
    TopologyByExample.anticompactSpace_of_pSpace_of_t1Space
private theorem clause520 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T1Space X) ∨ (TopologyByExample.AnticompactSpace X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr (@rule520 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies520 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨6, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause520 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule521 (X : Type u) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X]
    [WeaklyLocallyCompactSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PSpace.discreteTopology_of_weaklyLocallyCompactSpace
private theorem clause521 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PSpace X) ∨
    ¬(T1Space X) ∨ ¬(WeaklyLocallyCompactSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.PSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace X)).elim (fun h2 ↦ Or.inr
    (@rule521 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies521 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause521 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule522 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] (h2 : ∀ S : Set
    (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :
    LindelofSpace X :=
    TopologyByExample.lindelofSpace_of_paracompactSpace_of_ccc h2
private theorem clause522 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨ ¬(∀ S : Set
    (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨
    (LindelofSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀ S : Set (Set X), (∀ s
    ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim (fun h1 ↦ Or.inr
    (@rule522 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies522 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause522 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule523 (X : Type u) [TopologicalSpace X] [ParacompactSpace X]
    [CountablyCompactSpace X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_paracompactSpace_of_countablyCompactSpace
private theorem clause523 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨
    ¬(CountablyCompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CountablyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule523 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies523 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause523 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule524 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
    inferInstance
private theorem clause524 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨
    (TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr (@rule524 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies524 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause524 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule525 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] :
    TopologyByExample.MetacompactSpace X :=
    inferInstance
private theorem clause525 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨
    (TopologyByExample.MetacompactSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr (@rule525 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies525 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨89, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause525 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule526 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [RegularSpace X] :
    NormalSpace X :=
    TopologyByExample.normalSpace_of_paracompactSpace_of_regularSpace
private theorem clause526 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨
    ¬(RegularSpace X) ∨ (NormalSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace X)).elim
    (fun h1 ↦ Or.inr (@rule526 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies526 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause526 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule527 (X : Type u) [TopologicalSpace X] [ParacompactSpace X]
    [TopologyByExample.ScatteredSpace X] [TopologyByExample.HasDispersionPoint X] :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_paracompactSpace_of_scatteredSpace_of_hasDispersionPoint
private theorem clause527 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ ¬(TopologyByExample.HasDispersionPoint X) ∨
    (CompactSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h2 ↦ Or.inr (@rule527 X ‹TopologicalSpace
    X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies527 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause527 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule528 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    NormalSpace X :=
    TopologyByExample.normalSpace_of_paracompactSpace_of_t2Space
private theorem clause528 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨ ¬(T2Space X)
    ∨ (NormalSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun
    h1 ↦ Or.inr (@rule528 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies528 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause528 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule529 (X : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    [TopologyByExample.ScatteredSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_paracompactSpace_of_t2Space_of_scatteredSpace
private theorem clause529 (X : Type u) [TopologicalSpace X] : ¬(ParacompactSpace X) ∨ ¬(T2Space X)
    ∨ ¬(TopologyByExample.ScatteredSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (ParacompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h2 ↦ Or.inr
    (@rule529 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies529 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause529 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule530 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] [TopologyByExample.FiniteFundamentalGroupSpace X]
    [TopologyByExample.TorsionFreeFundamentalGroupSpace X] [Nonempty X] :
    SimplyConnectedSpace X :=
    TopologyByExample.CWComplexes.pathPreconnected_nonempty_finite_torsionFree_simplyConnected
private theorem clause530 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.FiniteFundamentalGroupSpace
    X) ∨ ¬(TopologyByExample.TorsionFreeFundamentalGroupSpace X) ∨ (SimplyConnectedSpace X) ∨
    ¬(Nonempty X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FiniteFundamentalGroupSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (SimplyConnectedSpace X)).elim Or.inl (fun h3 ↦ Or.inr ((Classical.em (Nonempty X)).elim (fun
    h4 ↦ False.elim (h3 (@rule530 X ‹TopologicalSpace X› h0 h1 h2 h4))) id)))) Or.inl)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies530 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, false), (⟨120,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P
    := proposition X)) h)) h)) h)) (clause530 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule531 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] [TopologyByExample.AdmitsHSpaceStructure X] :
    TopologyByExample.AbelianFundamentalGroupSpace X :=
    TopologyByExample.CWComplexes.pathPreconnected_admitsHSpaceStructure_abelianFundamentalGroup
private theorem clause531 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.AdmitsHSpaceStructure X) ∨
    (TopologyByExample.AbelianFundamentalGroupSpace X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.AdmitsHSpaceStructure X)).elim (fun h1 ↦ Or.inr (@rule531 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies531 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨66, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause531 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule532 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] :
    PreconnectedSpace X :=
    inferInstance
private theorem clause532 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr (@rule532 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies532 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause532 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule533 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
    TopologyByExample.stronglyConnectedSpace_of_pathPreconnectedSpace_scatteredSpace
private theorem clause533 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.ScatteredSpace X) ∨
    (TopologyByExample.StronglyConnectedSpace X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule533 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies533 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause533 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule534 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] [TopologyByExample.HasDispersionPoint X] (h3 : ¬(PreirreducibleSpace X)) :
    TopologyByExample.UltraconnectedSpace X :=
    TopologyByExample.ultraconnectedSpace_of_path_dispersion_not_preirreducible h3
private theorem clause534 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.HasDispersionPoint X) ∨
    (PreirreducibleSpace X) ∨ (TopologyByExample.UltraconnectedSpace X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (PreirreducibleSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule534 X ‹TopologicalSpace X› h0 h1
    h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies534 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true), (⟨138,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause534 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule535 (X : Type u) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace
    X] [TopologyByExample.HasDispersionPoint X] (h3 : ¬(LocallyPathConnectedSpace X)) :
    TopologyByExample.UltraconnectedSpace X :=
    TopologyByExample.ultraconnectedSpace_of_path_dispersion_not_locallyPathConnected h3
private theorem clause535 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.HasDispersionPoint X) ∨
    (LocallyPathConnectedSpace X) ∨ (TopologyByExample.UltraconnectedSpace X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasDispersionPoint X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (LocallyPathConnectedSpace X)).elim Or.inl (fun h2 ↦ Or.inr (@rule535 X ‹TopologicalSpace X› h0
    h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies535 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true), (⟨138,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause535 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule536 (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    CompletelyNormalSpace X :=
    inferInstance
private theorem clause536 (X : Type u) [TopologicalSpace X] : ¬(PerfectlyNormalSpace X) ∨
    (CompletelyNormalSpace X) :=
  (Classical.em (PerfectlyNormalSpace X)).elim (fun h0 ↦ Or.inr (@rule536 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies536 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨99, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause536 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule537 (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
    TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace
private theorem clause537 (X : Type u) [TopologicalSpace X] : ¬(PerfectlyNormalSpace X) ∨
    (TopologyByExample.CountablyParacompactSpace X) :=
  (Classical.em (PerfectlyNormalSpace X)).elim (fun h0 ↦ Or.inr (@rule537 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies537 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨99, of_decide_eq_true rfl⟩,
    false), (⟨41, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause537 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule538 (X : Type u) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    R0Space X :=
    TopologyByExample.r0Space_of_perfectlyNormalSpace
private theorem clause538 (X : Type u) [TopologicalSpace X] : ¬(PerfectlyNormalSpace X) ∨ (R0Space
    X) :=
  (Classical.em (PerfectlyNormalSpace X)).elim (fun h0 ↦ Or.inr (@rule538 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies538 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨99, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause538 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule539 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.HasCountableDispersionSet X :=
    inferInstance
private theorem clause539 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(TopologyByExample.BiconnectedSpace X) ∨ (TopologyByExample.HasCountableDispersionSet X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.BiconnectedSpace X)).elim (fun h2 ↦ Or.inr (@rule539 X ‹TopologicalSpace X›
    h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies539 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨68,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause539 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule540 (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] (h5 : ¬(CompactSpace X)) :
    ¬(TopologyByExample.FixedPointProperty X) :=
    PolishSpaces.not_fixedPointProperty_of_locallyCompact_locallyConnected_noncompact
      h5
private theorem clause540 (X : Type u) [TopologicalSpace X] :
    ¬(TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨
    ¬(LocallyCompactSpace X) ∨ ¬(LocallyConnectedSpace X) ∨ (CompactSpace X) ∨
    ¬(TopologyByExample.FixedPointProperty X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (LocallyCompactSpace X)).elim (fun h2 ↦ Or.inr ((Classical.em (LocallyConnectedSpace X)).elim
    (fun h3 ↦ Or.inr ((Classical.em (CompactSpace X)).elim Or.inl (fun h4 ↦ Or.inr (@rule540 X
    ‹TopologicalSpace X› h0 h1 h2 h3 h4)))) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies540 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true
    rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true
    (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) h)) h))
    h)) (clause540 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule541 (X : Type u) [TopologicalSpace X] [CompletelyRegularSpace X]
    [TopologyByExample.PseudocompactSpace X] [TopologyByExample.CountablyParacompactSpace X] :
    CountablyCompactSpace X :=
    TopologyByExample.countablyCompactSpace_of_pseudocompact_of_countablyParacompact
private theorem clause541 (X : Type u) [TopologicalSpace X] : ¬(CompletelyRegularSpace X) ∨
    ¬(TopologyByExample.PseudocompactSpace X) ∨ ¬(TopologyByExample.CountablyParacompactSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (CompletelyRegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PseudocompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyParacompactSpace X)).elim (fun h2 ↦ Or.inr (@rule541 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies541 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨39,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause541 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule542 (X : Type u) [TopologicalSpace X] [TopologyByExample.PunctiformSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    TopologyByExample.PolishSpaces.punctiform_totallyPathDisconnected
private theorem clause542 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.PunctiformSpace
    X) ∨ (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.PunctiformSpace X)).elim (fun h0 ↦ Or.inr (@rule542 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies542 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨101, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause542 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule543 (X : Type u) [TopologicalSpace X] [R0Space X] [T0Space X] :
    T1Space X :=
    inferInstance
private theorem clause543 (X : Type u) [TopologicalSpace X] : ¬(R0Space X) ∨ ¬(T0Space X) ∨
    (T1Space X) :=
  (Classical.em (R0Space X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦
    Or.inr (@rule543 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies543 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨102, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause543 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule544 (X : Type u) [TopologicalSpace X] [TopologyByExample.RadialSpace X]
    [CompactSpace X] [T2Space X] :
    SeqCompactSpace X :=
    TopologyByExample.CompactHausdorff.radial_compact_t2_seqCompact
private theorem clause544 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RadialSpace X) ∨
    ¬(CompactSpace X) ∨ ¬(T2Space X) ∨ (SeqCompactSpace X) :=
  (Classical.em (TopologyByExample.RadialSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (CompactSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h2 ↦ Or.inr
    (@rule544 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies544 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨103, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause544 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule545 (X : Type u) [TopologicalSpace X] [TopologyByExample.RadialSpace X]
    [TopologyByExample.CountablyTightSpace X] :
    FrechetUrysohnSpace X :=
    TopologyByExample.CompactHausdorff.radial_countablyTight_frechetUrysohn
private theorem clause545 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RadialSpace X) ∨
    ¬(TopologyByExample.CountablyTightSpace X) ∨ (FrechetUrysohnSpace X) :=
  (Classical.em (TopologyByExample.RadialSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountablyTightSpace X)).elim (fun h1 ↦ Or.inr (@rule545 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies545 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨103, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause545 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule546 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.RationallyAcyclicSpace X] :
    PreconnectedSpace X :=
    TopologyByExample.CWComplexes.rationallyAcyclic_connected
private theorem clause546 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.RationallyAcyclicSpace X) ∨ (PreconnectedSpace X) :=
  (Classical.em (TopologyByExample.RationallyAcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule546 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies546 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨104, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause546 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule547 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.RationallyAcyclicSpace X] :
    ¬(TopologyByExample.EulerCharacteristicZeroSpace X) :=
    TopologyByExample.CWComplexes.rationallyAcyclic_not_eulerCharacteristicZero
private theorem clause547 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.RationallyAcyclicSpace X) ∨
    ¬(TopologyByExample.EulerCharacteristicZeroSpace X) :=
  (Classical.em (TopologyByExample.RationallyAcyclicSpace X)).elim (fun h0 ↦ Or.inr (@rule547 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies547 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨104, of_decide_eq_true rfl⟩,
    false), (⟨49, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause547 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule548 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.RationallyAcyclicSpace X] [TopologyByExample.TorsionFreeHomologySpace X] :
    TopologyByExample.AcyclicSpace X :=
    TopologyByExample.CWComplexes.rationallyAcyclic_torsionFreeHomology_acyclic
private theorem clause548 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.RationallyAcyclicSpace X) ∨ ¬(TopologyByExample.TorsionFreeHomologySpace X)
    ∨ (TopologyByExample.AcyclicSpace X) :=
  (Classical.em (TopologyByExample.RationallyAcyclicSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.TorsionFreeHomologySpace X)).elim (fun h1 ↦ Or.inr (@rule548 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies548 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨104, of_decide_eq_true rfl⟩,
    false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause548 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule549 (X : Type u) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X] :
    CompletelyRegularSpace X :=
    inferInstance
private theorem clause549 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RealcompactSpace
    X) ∨ (CompletelyRegularSpace X) :=
  (Classical.em (TopologyByExample.RealcompactSpace X)).elim (fun h0 ↦ Or.inr (@rule549 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies549 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨105, of_decide_eq_true rfl⟩,
    false), (⟨26, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause549 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule550 (X : Type u) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X] :
    T2Space X :=
    inferInstance
private theorem clause550 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RealcompactSpace
    X) ∨ (T2Space X) :=
  (Classical.em (TopologyByExample.RealcompactSpace X)).elim (fun h0 ↦ Or.inr (@rule550 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies550 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨105, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause550 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule551 (X : Type u) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X]
    [TopologyByExample.PseudocompactSpace X] :
    CompactSpace X :=
    TopologyByExample.RealcompactSpace.compactSpace
private theorem clause551 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RealcompactSpace
    X) ∨ ¬(TopologyByExample.PseudocompactSpace X) ∨ (CompactSpace X) :=
  (Classical.em (TopologyByExample.RealcompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PseudocompactSpace X)).elim (fun h1 ↦ Or.inr (@rule551 X ‹TopologicalSpace
    X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies551 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨105, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause551 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule552 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [HereditarilyLindelofSpace X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.perfectlyNormalSpace_of_regularSpace_of_hereditarilyLindelofSpace
private theorem clause552 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(HereditarilyLindelofSpace X) ∨ (PerfectlyNormalSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (HereditarilyLindelofSpace
    X)).elim (fun h1 ↦ Or.inr (@rule552 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies552 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨73, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause552 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule553 (X : Type u) [TopologicalSpace X] [RegularSpace X] :
    R0Space X :=
    TopologyByExample.r0Space_of_regularSpace
private theorem clause553 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ (R0Space X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr (@rule553 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies553 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause553 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule554 (X : Type u) [TopologicalSpace X] [RegularSpace X] :
    TopologyByExample.SemiregularSpace X :=
    inferInstance
private theorem clause554 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    (TopologyByExample.SemiregularSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr (@rule554 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies554 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨112, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause554 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule555 (X : Type u) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] :
    NormalSpace X :=
    inferInstance
private theorem clause555 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(LindelofSpace
    X) ∨ (NormalSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (LindelofSpace X)).elim (fun
    h1 ↦ Or.inr (@rule555 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies555 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause555 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule556 (X : Type u) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] :
    ParacompactSpace X :=
    TopologyByExample.paracompactSpace_of_regularSpace_of_lindelofSpace
private theorem clause556 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(LindelofSpace
    X) ∨ (ParacompactSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (LindelofSpace X)).elim (fun
    h1 ↦ Or.inr (@rule556 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies556 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause556 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule557 (X : Type u) [TopologicalSpace X] [RegularSpace X] [NormalSpace X]
    [TopologyByExample.FiniteCantorBendixsonRankSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_regularSpace_of_normalSpace_of_finiteCBRank
private theorem clause557 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(NormalSpace X)
    ∨ ¬(TopologyByExample.FiniteCantorBendixsonRankSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.FiniteCantorBendixsonRankSpace X)).elim (fun h2 ↦
    Or.inr (@rule557 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies557 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause557 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule558 (X : Type u) [TopologicalSpace X] [RegularSpace X] [NormalSpace X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    PerfectlyNormalSpace X :=
    TopologyByExample.perfectlyNormalSpace_of_regularSpace_of_normalSpace_of_sigmaLocallyFiniteBase
private theorem clause558 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(NormalSpace X)
    ∨ ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (PerfectlyNormalSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (NormalSpace X)).elim (fun
    h1 ↦ Or.inr ((Classical.em (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h2 ↦ Or.inr
    (@rule558 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies558 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause558 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule559 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
    TopologyByExample.arcConnectedSpace_of_regular_pathPreconnected_locallyArcConnected
private theorem clause559 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(TopologyByExample.PathPreconnectedSpace X) ∨ ¬(TopologyByExample.LocallyArcConnectedSpace X)
    ∨ (TopologyByExample.ArcConnectedSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.PathPreconnectedSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.LocallyArcConnectedSpace X)).elim (fun h2 ↦ Or.inr (@rule559 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies559 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause559 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule560 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    TopologyByExample.CountablyParacompactSpace X :=
    TopologyByExample.countablyParacompactSpace_of_regularSpace_of_sigmaLocallyFiniteBase
private theorem clause560 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (TopologyByExample.CountablyParacompactSpace X)
    :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h1 ↦ Or.inr (@rule560 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies560 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause560 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule561 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    NormalSpace X :=
    TopologyByExample.normalSpace_of_sigmaLocallyFiniteBase
private theorem clause561 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (NormalSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h1 ↦ Or.inr (@rule561 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies561 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause561 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule562 (X : Type u) [TopologicalSpace X] [RegularSpace X] [T0Space X]
    [TopologyByExample.SigmaLocallyFiniteBase X] :
    TopologicalSpace.MetrizableSpace X :=
    TopologyByExample.metrizableSpace_of_sigmaLocallyFiniteBase
private theorem clause562 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(T0Space X) ∨
    ¬(TopologyByExample.SigmaLocallyFiniteBase X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (TopologyByExample.SigmaLocallyFiniteBase X)).elim (fun h2 ↦ Or.inr
    (@rule562 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies562 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause562 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule563 (X : Type u) [TopologicalSpace X] [RegularSpace X] [T2Space X]
    [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace X :=
    inferInstance
private theorem clause563 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨ ¬(T2Space X) ∨
    ¬(SecondCountableTopology X) ∨ (TopologicalSpace.MetrizableSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space X)).elim (fun h1 ↦
    Or.inr ((Classical.em (SecondCountableTopology X)).elim (fun h2 ↦ Or.inr (@rule563 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies563 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause563 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule564 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [WeaklyLocallyCompactSpace X] :
    BaireSpace X :=
    TopologyByExample.baireSpace_of_regularSpace_of_weaklyLocallyCompactSpace
private theorem clause564 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (BaireSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule564 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies564 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause564 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule565 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [WeaklyLocallyCompactSpace X] :
    CompletelyRegularSpace X :=
    TopologyByExample.completelyRegularSpace_of_regularSpace_of_weaklyLocallyCompactSpace
private theorem clause565 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (CompletelyRegularSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule565 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies565 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause565 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule566 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [WeaklyLocallyCompactSpace X] :
    LocallyCompactSpace X :=
    TopologyByExample.locallyCompactSpace_of_regularSpace_of_weaklyLocallyCompactSpace
private theorem clause566 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (LocallyCompactSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule566 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies566 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause566 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule567 (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [WeaklyLocallyCompactSpace X] :
    TopologyByExample.LocallyRelativelyCompactSpace X :=
    TopologyByExample.LocallyRelativelyCompactSpace.of_weaklyLocallyCompactSpace_of_regularSpace
private theorem clause567 (X : Type u) [TopologicalSpace X] : ¬(RegularSpace X) ∨
    ¬(WeaklyLocallyCompactSpace X) ∨ (TopologyByExample.LocallyRelativelyCompactSpace X) :=
  (Classical.em (RegularSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (WeaklyLocallyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule567 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies567 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause567 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule568 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] :
    TopologyByExample.AbelianHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.rigid_abelianHomeomorphismGroup
private theorem clause568 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (TopologyByExample.AbelianHomeomorphismGroup X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr (@rule568 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies568 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause568 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule569 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
    TopologyByExample.HomeoGroups.rigid_compactOpenHomeoGroup
private theorem clause569 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (TopologyByExample.CompactOpenHomeoGroup X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr (@rule569 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies569 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨21, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause569 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule570 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] :
    TopologyByExample.FiniteHomeomorphismGroup X :=
    TopologyByExample.HomeoGroups.rigid_finiteHomeomorphismGroup
private theorem clause570 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (TopologyByExample.FiniteHomeomorphismGroup X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr (@rule570 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies570 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨55, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause570 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule571 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] :
    T0Space X :=
    TopologyByExample.rigid_t0Space
private theorem clause571 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (T0Space X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr (@rule571 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies571 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause571 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule572 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] (h2 :
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X)) :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
    TopologyByExample.HomeoGroups.rigid_not_hfpp_not_admitsGroup h2
private theorem clause572 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (TopologyByExample.HomeomorphismFixedPointProperty X) ∨
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomeomorphismFixedPointProperty X)).elim Or.inl (fun h1 ↦ Or.inr (@rule572 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies572 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause572
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule573 (X : Type u) [TopologicalSpace X] [TopologyByExample.RigidSpace X] (h2 :
    ¬(TopologyByExample.HomeomorphismFixedPointProperty X)) :
    Subsingleton X :=
    TopologyByExample.HomeoGroups.rigid_not_hfpp_subsingleton h2
private theorem clause573 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.RigidSpace X) ∨
    (TopologyByExample.HomeomorphismFixedPointProperty X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.RigidSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HomeomorphismFixedPointProperty X)).elim Or.inl (fun h1 ↦ Or.inr (@rule573 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies573 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨107, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause573 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule574 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :
    TopologicalSpace.SeparableSpace X :=
    TopologyByExample.CompactHausdorff.scattered_ccc_separable h2
private theorem clause574 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable) ∨ (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀ S :
    Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)).elim (fun
    h1 ↦ Or.inr (@rule574 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies574 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause574 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule575 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] :
    BaireSpace X :=
    TopologyByExample.baireSpace_of_scatteredSpace
private theorem clause575 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (BaireSpace X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr (@rule575 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies575 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause575 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule576 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] :
    T0Space X :=
    inferInstance
private theorem clause576 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (T0Space X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr (@rule576 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies576 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause576 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule577 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
    TopologyByExample.isCompletelyMetrizableSpace_of_scatteredSpace
private theorem clause577 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(TopologicalSpace.MetrizableSpace X) ∨ (TopologicalSpace.IsCompletelyMetrizableSpace X)
    :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.MetrizableSpace X)).elim (fun h1 ↦ Or.inr (@rule577 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies577 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause577 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule578 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.zeroDimensionalSpace_of_scatteredSpace_of_metrizableSpace
private theorem clause578 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(TopologicalSpace.MetrizableSpace X) ∨ (ZeroDimensionalSpace X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.MetrizableSpace X)).elim (fun h1 ↦ Or.inr (@rule578 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies578 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause578 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule579 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(ContractibleSpace X) :=
    TopologyByExample.PolishSpaces.scattered_no_isolated_not_contractible h2
private theorem clause579 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨ ¬(ContractibleSpace X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule579 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies579 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨29, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause579
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule580 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.HasDispersionPoint X) :=
    TopologyByExample.PolishSpaces.scattered_no_isolated_not_hasDispersionPoint h2
private theorem clause580 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨ ¬(TopologyByExample.HasDispersionPoint X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule580 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies580 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨69, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause580
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule581 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.FixedPointProperty X) :=
    TopologyByExample.PolishSpaces.scattered_no_isolated_not_fixedPointProperty h2
private theorem clause581 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨ ¬(TopologyByExample.FixedPointProperty X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule581 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies581 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause581
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule582 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
    TopologyByExample.PolishSpaces.scattered_no_isolated_not_admitsTopologicalGroupStructure h2
private theorem clause582 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule582 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies582 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, false)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_false (P := proposition X)) h)) (clause582
    X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule583 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    TopologyByExample.NowhereLocallyCompactSpace X :=
    TopologyByExample.PolishSpaces.scattered_no_isolated_nowhereLocallyCompact h2
private theorem clause583 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨ (TopologyByExample.NowhereLocallyCompactSpace X)
    :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule583 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies583 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨93, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause583 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule584 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2
    : ¬(TopologyByExample.HasIsolatedPoint X)) :
    Subsingleton X :=
    TopologyByExample.subsingleton_of_scatteredSpace_of_not_hasIsolatedPoint h2
private theorem clause584 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ (TopologyByExample.HasIsolatedPoint X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasIsolatedPoint X)).elim Or.inl (fun h1 ↦ Or.inr (@rule584 X
    ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies584 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause584 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule585 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologyByExample.ScatteredSpace X] [TopologyByExample.CountableDenseHomogeneousSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.scattered_secondCountable_cdh_discrete
private theorem clause585 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨
    (DiscreteTopology X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h2 ↦ Or.inr (@rule585 X
    ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies585 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause585 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule586 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologyByExample.ScatteredSpace X] :
    Countable X :=
    TopologyByExample.PolishSpaces.scattered_secondCountable_countable
private theorem clause586 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (Countable X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule586 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies586 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause586 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule587 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologyByExample.ScatteredSpace X] :
    SigmaCompactSpace X :=
    TopologyByExample.PolishSpaces.scattered_secondCountable_sigmaCompact
private theorem clause587 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(TopologyByExample.ScatteredSpace X) ∨ (SigmaCompactSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.ScatteredSpace X)).elim (fun h1 ↦ Or.inr (@rule587 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies587 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause587 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule588 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [T1Space X] :
    TotallyDisconnectedSpace X :=
    inferInstance
private theorem clause588 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(T1Space X) ∨ (TotallyDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr (@rule588 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies588 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause588 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule589 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [T1Space X] [TopologyByExample.RigidSpace X] :
    DiscreteTopology X :=
    TopologyByExample.PolishSpaces.scattered_t1_rigid_discrete
private theorem clause589 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(T1Space X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.RigidSpace X)).elim (fun h2 ↦
    Or.inr (@rule589 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies589 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause589 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule590 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [T1Space X] [TopologyByExample.RigidSpace X] :
    Subsingleton X :=
    TopologyByExample.PolishSpaces.scattered_t1_rigid_subsingleton
private theorem clause590 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(T1Space X) ∨ ¬(TopologyByExample.RigidSpace X) ∨ (Subsingleton X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.RigidSpace X)).elim (fun h2 ↦
    Or.inr (@rule590 X ‹TopologicalSpace X› h0 h1 h2)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies590 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause590 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule591 (X : Type u) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X]
    [TopologyByExample.WeightAtMostContinuum X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.scattered_weightAtMostContinuum_cardAtMostContinuum
private theorem clause591 (X : Type u) [TopologicalSpace X] : ¬(TopologyByExample.ScatteredSpace
    X) ∨ ¬(TopologyByExample.WeightAtMostContinuum X) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.WeightAtMostContinuum X)).elim (fun h1 ↦ Or.inr (@rule591 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies591 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause591 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule592 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologyByExample.CountableDenseHomogeneousSpace X] :
    TopologyByExample.OpenOrbitsSpace X :=
    TopologyByExample.OpenProblemTheorems.openOrbitsSpace_of_secondCountable_cdh
private theorem clause592 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (TopologyByExample.OpenOrbitsSpace X)
    :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h1 ↦ Or.inr (@rule592 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies592 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause592 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule593 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    FirstCountableTopology X :=
    inferInstance
private theorem clause593 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (FirstCountableTopology X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule593 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies593 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause593 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule594 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    HereditarilyLindelofSpace X :=
    inferInstance
private theorem clause594 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (HereditarilyLindelofSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule594 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies594 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨73, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause594 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule595 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologyByExample.HereditarilySeparableSpace X :=
    TopologyByExample.CompactHausdorff.secondCountable_hereditarilySeparable
private theorem clause595 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (TopologyByExample.HereditarilySeparableSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule595 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies595 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨75, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause595 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule596 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    LindelofSpace X :=
    inferInstance
private theorem clause596 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (LindelofSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule596 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies596 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause596 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule597 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologicalSpace.SeparableSpace X :=
    inferInstance
private theorem clause597 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (TopologicalSpace.SeparableSpace X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule597 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies597 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause597 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule598 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologyByExample.SigmaLocallyFiniteBase X :=
    inferInstance
private theorem clause598 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (TopologyByExample.SigmaLocallyFiniteBase X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule598 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies598 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause598 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule599 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.secondCountable_weightAtMostContinuum
private theorem clause599 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr (@rule599 X ‹TopologicalSpace X›
    h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies599 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause599 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule600 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] (h2 : ∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder) :
    TopologyByExample.EmbeddableInRealLine X :=
    TopologyByExample.PolishSpaces.secondCountable_linearlyOrderable_embeddableInRealLine h2
private theorem clause600 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨ ¬(∃ o
    : LinearOrder X, @OrderTopology X _ o.toPreorder) ∨ (TopologyByExample.EmbeddableInRealLine X)
    :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (∃ o :
    LinearOrder X, @OrderTopology X _ o.toPreorder)).elim (fun h1 ↦ Or.inr (@rule600 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies600 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause600 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule601 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X] :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.cardinalityAtMostTwoToContinuum_of_secondCountable_t0
private theorem clause601 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(T0Space X) ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr (@rule601 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies601 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause601 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule602 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X] :
    Cardinal.mk X ≤ Cardinal.continuum :=
    TopologyByExample.CompactHausdorff.secondCountable_t0_cardinalityAtMostContinuum
private theorem clause602 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(T0Space X) ∨ (Cardinal.mk X ≤ Cardinal.continuum) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr (@rule602 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies602 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause602 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule603 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X]
    (h3 : ¬(Cardinal.mk X < Cardinal.continuum)) :
    Cardinal.mk X = Cardinal.continuum :=
    TopologyByExample.cardinalityContinuum_of_secondCountable_t0_not_less h3
private theorem clause603 (X : Type u) [TopologicalSpace X] : ¬(SecondCountableTopology X) ∨
    ¬(T0Space X) ∨ (Cardinal.mk X < Cardinal.continuum) ∨ (Cardinal.mk X = Cardinal.continuum) :=
  (Classical.em (SecondCountableTopology X)).elim (fun h0 ↦ Or.inr ((Classical.em (T0Space X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (Cardinal.mk X < Cardinal.continuum)).elim Or.inl (fun h2 ↦
    Or.inr (@rule603 X ‹TopologicalSpace X› h0 h1 h2)))) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies603 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true), (⟨16,
    of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P := proposition X) (Or.imp_right
    (Satisfies.singleton_true (P := proposition X)) h)) h)) (clause603 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule604 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologyByExample.CountableDenseHomogeneousSpace X] :
    T0Space X :=
    TopologyByExample.separable_cdh_t0Space
private theorem clause604 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨ (T0Space X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.CountableDenseHomogeneousSpace X)).elim (fun h1 ↦ Or.inr (@rule604 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies604 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause604 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule605 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologyByExample.FullyT4Space X] :
    LindelofSpace X :=
    TopologyByExample.lindelofSpace_of_separableSpace_of_fullyT4Space
private theorem clause605 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(TopologyByExample.FullyT4Space X) ∨ (LindelofSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.FullyT4Space X)).elim (fun h1 ↦ Or.inr (@rule605 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies605 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause605 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule606 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
    TopologyByExample.countableChainCondition_of_separableSpace
private theorem clause606 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)
    :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr (@rule606 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies606 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause606 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule607 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologyByExample.MetacompactSpace X] :
    LindelofSpace X :=
    TopologyByExample.lindelofSpace_of_separableSpace_of_metacompactSpace
private theorem clause607 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(TopologyByExample.MetacompactSpace X) ∨ (LindelofSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.MetacompactSpace X)).elim (fun h1 ↦ Or.inr (@rule607 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies607 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨89, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause607 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule608 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] :
    SecondCountableTopology X :=
    letI := TopologicalSpace.pseudoMetrizableSpaceUniformity X; haveI :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X;
      UniformSpace.secondCountable_of_separable X
private theorem clause608 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.MetrizableSpace
    X) ∨ ¬(TopologicalSpace.SeparableSpace X) ∨ (SecondCountableTopology X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologicalSpace.SeparableSpace X)).elim (fun h1 ↦ Or.inr (@rule608 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies608 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause608 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule609 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (h2
    : ∀ s : Set X, s.Countable → IsCompact (closure s)) :
    CompactSpace X :=
    TopologyByExample.compactSpace_of_separableSpace_of_omegaBounded h2
private theorem clause609 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(∀ s : Set X, s.Countable → IsCompact (closure s)) ∨ (CompactSpace X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (∀ s :
    Set X, s.Countable → IsCompact (closure s))).elim (fun h1 ↦ Or.inr (@rule609 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies609 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨94, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause609 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule610 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [RegularSpace X] :
    TopologyByExample.WeightAtMostContinuum X :=
    TopologyByExample.CompactHausdorff.separable_regular_weightAtMostContinuum
private theorem clause610 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(RegularSpace X) ∨ (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (RegularSpace X)).elim (fun h1 ↦ Or.inr (@rule610 X ‹TopologicalSpace X› h0 h1)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies610 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause610 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule611 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [T1Space X] [TopologyByExample.CountableDenseHomogeneousSpace X]
    [TopologyByExample.TorsionHomeomorphismGroup X] :
    DiscreteTopology X :=
    TopologyByExample.HomeoGroups.separable_t1_cdh_torsion_discrete
private theorem clause611 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(T1Space X) ∨ ¬(TopologyByExample.CountableDenseHomogeneousSpace X) ∨
    ¬(TopologyByExample.TorsionHomeomorphismGroup X) ∨ (DiscreteTopology X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T1Space
    X)).elim (fun h1 ↦ Or.inr ((Classical.em (TopologyByExample.CountableDenseHomogeneousSpace
    X)).elim (fun h2 ↦ Or.inr ((Classical.em (TopologyByExample.TorsionHomeomorphismGroup X)).elim
    (fun h3 ↦ Or.inr (@rule611 X ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies611 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨133,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause611 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule612 (X : Type u) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [T2Space X] :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
    TopologyByExample.cardinalityAtMostTwoToContinuum_of_separable_t2
private theorem clause612 (X : Type u) [TopologicalSpace X] : ¬(TopologicalSpace.SeparableSpace X)
    ∨ ¬(T2Space X) ∨ (Cardinal.mk X ≤ 2 ^ Cardinal.continuum) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (T2Space
    X)).elim (fun h1 ↦ Or.inr (@rule612 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies612 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause612 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule613 (X : Type u) [TopologicalSpace X] [SequentialSpace X]
    [CountablyCompactSpace X] :
    SeqCompactSpace X :=
    inferInstance
private theorem clause613 (X : Type u) [TopologicalSpace X] : ¬(SequentialSpace X) ∨
    ¬(CountablyCompactSpace X) ∨ (SeqCompactSpace X) :=
  (Classical.em (SequentialSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (CountablyCompactSpace
    X)).elim (fun h1 ↦ Or.inr (@rule613 X ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies613 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨114, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause613 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule614 (X : Type u) [TopologicalSpace X] [SequentialSpace X] :
    TopologyByExample.CountablyTightSpace X :=
    TopologyByExample.CompactHausdorff.sequential_countablyTight
private theorem clause614 (X : Type u) [TopologicalSpace X] : ¬(SequentialSpace X) ∨
    (TopologyByExample.CountablyTightSpace X) :=
  (Classical.em (SequentialSpace X)).elim (fun h0 ↦ Or.inr (@rule614 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies614 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨114, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause614 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule615 (X : Type u) [TopologicalSpace X] [SequentialSpace X]
    [TopologyByExample.SequentiallyDiscreteSpace X] :
    DiscreteTopology X :=
    TopologyByExample.discreteTopology_of_sequentialSpace_of_sequentiallyDiscreteSpace
private theorem clause615 (X : Type u) [TopologicalSpace X] : ¬(SequentialSpace X) ∨
    ¬(TopologyByExample.SequentiallyDiscreteSpace X) ∨ (DiscreteTopology X) :=
  (Classical.em (SequentialSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em
    (TopologyByExample.SequentiallyDiscreteSpace X)).elim (fun h1 ↦ Or.inr (@rule615 X
    ‹TopologicalSpace X› h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies615 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨114, of_decide_eq_true rfl⟩,
    false), (⟨116, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause615 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule616 (X : Type u) [TopologicalSpace X] [SeqCompactSpace X] :
    CountablyCompactSpace X :=
    inferInstance
private theorem clause616 (X : Type u) [TopologicalSpace X] : ¬(SeqCompactSpace X) ∨
    (CountablyCompactSpace X) :=
  (Classical.em (SeqCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule616 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies616 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨115, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause616 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule617 (X : Type u) [TopologicalSpace X] [SeqCompactSpace X] (h2 : ¬(Finite X)) :
    TopologyByExample.HasNontrivialConvergentSequence X :=
    TopologyByExample.CompactHausdorff.seqCompact_infinite_hasNontrivialConvergentSequence h2
private theorem clause617 (X : Type u) [TopologicalSpace X] : ¬(SeqCompactSpace X) ∨ (Finite X) ∨
    (TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (SeqCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (Finite X)).elim Or.inl
    (fun h1 ↦ Or.inr (@rule617 X ‹TopologicalSpace X› h0 h1)))) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies617 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨115, of_decide_eq_true rfl⟩,
    false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨71, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_true (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause617 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule618 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.SequentiallyDiscreteSpace X] [FrechetUrysohnSpace X] :
    DiscreteTopology X :=
    TopologyByExample.SequentiallyDiscreteSpace.discreteTopology
private theorem clause618 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SequentiallyDiscreteSpace X) ∨ ¬(FrechetUrysohnSpace X) ∨ (DiscreteTopology
    X) :=
  (Classical.em (TopologyByExample.SequentiallyDiscreteSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (FrechetUrysohnSpace X)).elim (fun h1 ↦ Or.inr (@rule618 X ‹TopologicalSpace X›
    h0 h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies618 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨116, of_decide_eq_true rfl⟩,
    false), (⟨62, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] (topologyRow
    X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause618 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule619 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.SequentiallyDiscreteSpace X] :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
    TopologyByExample.CompactHausdorff.sequentiallyDiscrete_not_hasNontrivialConvergentSequence
private theorem clause619 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SequentiallyDiscreteSpace X) ∨
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
  (Classical.em (TopologyByExample.SequentiallyDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule619 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies619 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨116, of_decide_eq_true rfl⟩,
    false), (⟨71, of_decide_eq_true rfl⟩, false)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_false (P :=
    proposition X)) (clause619 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule620 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.SequentiallyDiscreteSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
    TopologyByExample.SequentiallyDiscreteSpace.totallyPathDisconnectedSpace
private theorem clause620 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SequentiallyDiscreteSpace X) ∨
    (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (TopologyByExample.SequentiallyDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule620 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies620 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨116, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause620 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule621 (X : Type u) [TopologicalSpace X]
    [TopologyByExample.SequentiallyDiscreteSpace X] [SeqCompactSpace X] :
    Finite X :=
    TopologyByExample.SequentiallyDiscreteSpace.finite
private theorem clause621 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.SequentiallyDiscreteSpace X) ∨ ¬(SeqCompactSpace X) ∨ (Finite X) :=
  (Classical.em (TopologyByExample.SequentiallyDiscreteSpace X)).elim (fun h0 ↦ Or.inr
    ((Classical.em (SeqCompactSpace X)).elim (fun h1 ↦ Or.inr (@rule621 X ‹TopologicalSpace X› h0
    h1)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies621 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨116, of_decide_eq_true rfl⟩,
    false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]
    (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (Satisfies.singleton_true (P := proposition X)) h)) (clause621 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule622 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X] :
    LindelofSpace X :=
    inferInstance
private theorem clause622 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    (LindelofSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr (@rule622 X ‹TopologicalSpace X› h0))
    Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies622 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause622 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule623 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X] [RegularSpace X]
    [T1Space X] [TopologyByExample.HasCountableDispersionSet X] :
    TopologyByExample.DimAtMostOneSpace X :=
    TopologyByExample.PolishSpaces.sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne
private theorem clause623 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    ¬(RegularSpace X) ∨ ¬(T1Space X) ∨ ¬(TopologyByExample.HasCountableDispersionSet X) ∨
    (TopologyByExample.DimAtMostOneSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.HasCountableDispersionSet X)).elim (fun h3 ↦ Or.inr (@rule623 X
    ‹TopologicalSpace X› h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies623 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨68,
    of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause623 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule624 (X : Type u) [TopologicalSpace X] [SigmaCompactSpace X] [RegularSpace X]
    [T1Space X] [TopologyByExample.PunctiformSpace X] :
    ZeroDimensionalSpace X :=
    TopologyByExample.PolishSpaces.sigmaCompact_regular_t1_punctiform_zeroDimensional
private theorem clause624 (X : Type u) [TopologicalSpace X] : ¬(SigmaCompactSpace X) ∨
    ¬(RegularSpace X) ∨ ¬(T1Space X) ∨ ¬(TopologyByExample.PunctiformSpace X) ∨
    (ZeroDimensionalSpace X) :=
  (Classical.em (SigmaCompactSpace X)).elim (fun h0 ↦ Or.inr ((Classical.em (RegularSpace X)).elim
    (fun h1 ↦ Or.inr ((Classical.em (T1Space X)).elim (fun h2 ↦ Or.inr ((Classical.em
    (TopologyByExample.PunctiformSpace X)).elim (fun h3 ↦ Or.inr (@rule624 X ‹TopologicalSpace X›
    h0 h1 h2 h3)) Or.inl)) Or.inl)) Or.inl)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies624 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨101,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P :=
    proposition X) (Or.imp_right (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right
    (fun h ↦ Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P
    := proposition X)) h)) h)) h)) (clause624 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

end TopologyByExample.Generated.StudyTheory
