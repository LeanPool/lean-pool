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

private theorem rule875 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.SubmetrizableSpace X := by
  have s1 : TopologyByExample.SubmetrizableSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → TopologicalSpace.MetrizableSpace Empty := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Empty)
    have v_metrizable : TopologicalSpace.MetrizableSpace Empty := (i_2 v_discrete)
    have i_3 : (TopologicalSpace.MetrizableSpace Empty) → TopologyByExample.SubmetrizableSpace
      Empty := by
      intro h1
      exact (TopologyByExample.SubmetrizableSpace.of_metrizableSpace :
        TopologyByExample.SubmetrizableSpace Empty)
    have v_submetrizable : TopologyByExample.SubmetrizableSpace Empty := (i_3 v_metrizable)
    exact v_submetrizable
  have s2 : TopologyByExample.SubmetrizableSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → TopologicalSpace.MetrizableSpace Unit := by
      intro h1
      exact (inferInstance : TopologicalSpace.MetrizableSpace Unit)
    have v_metrizable : TopologicalSpace.MetrizableSpace Unit := (i_2 v_discrete)
    have i_3 : (TopologicalSpace.MetrizableSpace Unit) → TopologyByExample.SubmetrizableSpace Unit
      := by
      intro h1
      exact (TopologyByExample.SubmetrizableSpace.of_metrizableSpace :
        TopologyByExample.SubmetrizableSpace Unit)
    have v_submetrizable : TopologyByExample.SubmetrizableSpace Unit := (i_3 v_metrizable)
    exact v_submetrizable
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.submetrizableSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.submetrizableSpace_iff h.some).2 s2
private theorem clause875 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.SubmetrizableSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule875 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies875 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨125, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause875 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule876 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TDSpace X := by
  have s1 : TopologyByExample.TDSpace Empty := by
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
    have i_3 : (T1Space Empty) → TopologyByExample.TDSpace Empty := by
      intro h1
      exact (TopologyByExample.tdSpace_of_t1Space : TopologyByExample.TDSpace Empty)
    have v_t_d : TopologyByExample.TDSpace Empty := (i_3 v_t1)
    exact v_t_d
  have s2 : TopologyByExample.TDSpace Unit := by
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
    have i_3 : (T1Space Unit) → TopologyByExample.TDSpace Unit := by
      intro h1
      exact (TopologyByExample.tdSpace_of_t1Space : TopologyByExample.TDSpace Unit)
    have v_t_d : TopologyByExample.TDSpace Unit := (i_3 v_t1)
    exact v_t_d
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.tdSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.tdSpace_iff h.some).2 s2
private theorem clause876 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TDSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule876 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies876 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨127, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause876 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule877 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    T0Space X := by
  have s1 : T0Space Empty := by
    have v_rigid : TopologyByExample.RigidSpace Empty :=
      TopologyByExample.PolishSpaces.rigid_of_isEmpty
    have i_1 : (TopologyByExample.RigidSpace Empty) → T0Space Empty := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Empty)
    have v_t0 : T0Space Empty := (i_1 v_rigid)
    exact v_t0
  have s2 : T0Space Unit := by
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_1 : (TopologyByExample.RigidSpace Unit) → T0Space Unit := by
      intro h1
      exact (TopologyByExample.rigid_t0Space : T0Space Unit)
    have v_t0 : T0Space Unit := (i_1 v_rigid)
    exact v_t0
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.t0Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.t0Space_iff h.some).2 s2
private theorem clause877 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (T0Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule877 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies877 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause877 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule878 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    T1Space X := by
  have s1 : T1Space Empty := by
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
    exact v_t1
  have s2 : T1Space Unit := by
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
    exact v_t1
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.t1Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.t1Space_iff h.some).2 s2
private theorem clause878 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (T1Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule878 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies878 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause878 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule879 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    T2Space X := by
  have s1 : T2Space Empty := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Empty) → T2Space Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Empty)
    have v_t2 : T2Space Empty := (i_1 v_cw_complex)
    exact v_t2
  have s2 : T2Space Unit := by
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_1 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_1 v_cw_complex)
    exact v_t2
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.t2Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.t2Space_iff h.some).2 s2
private theorem clause879 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (T2Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule879 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies879 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause879 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule880 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionFreeFundamentalGroupSpace X := by
  have s1 : TopologyByExample.TorsionFreeFundamentalGroupSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.TorsionFreeFundamentalGroupSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_torsionFreeFundamentalGroup :
        TopologyByExample.TorsionFreeFundamentalGroupSpace Empty)
    have v_torsion_free_fundamental_group : TopologyByExample.TorsionFreeFundamentalGroupSpace
      Empty := (i_1 v_subsingleton)
    exact v_torsion_free_fundamental_group
  have s2 : TopologyByExample.TorsionFreeFundamentalGroupSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.TorsionFreeFundamentalGroupSpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_torsionFreeFundamentalGroup :
        TopologyByExample.TorsionFreeFundamentalGroupSpace Unit)
    have v_torsion_free_fundamental_group : TopologyByExample.TorsionFreeFundamentalGroupSpace Unit
      := (i_1 v_subsingleton)
    exact v_torsion_free_fundamental_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.torsionFreeFundamentalGroupSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.torsionFreeFundamentalGroupSpace_iff h.some).2 s2
private theorem clause880 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionFreeFundamentalGroupSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule880 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies880 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨131, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause880 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule881 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionFreeHomologySpace X := by
  have s1 : TopologyByExample.TorsionFreeHomologySpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.TorsionFreeHomologySpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_torsionFreeHomology :
        TopologyByExample.TorsionFreeHomologySpace Empty)
    have v_torsion_free_homology : TopologyByExample.TorsionFreeHomologySpace Empty := (i_1
      v_subsingleton)
    exact v_torsion_free_homology
  have s2 : TopologyByExample.TorsionFreeHomologySpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.TorsionFreeHomologySpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_torsionFreeHomology :
        TopologyByExample.TorsionFreeHomologySpace Unit)
    have v_torsion_free_homology : TopologyByExample.TorsionFreeHomologySpace Unit := (i_1
      v_subsingleton)
    exact v_torsion_free_homology
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.torsionFreeHomologySpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.torsionFreeHomologySpace_iff h.some).2 s2
private theorem clause881 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionFreeHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule881 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies881 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨132, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause881 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule882 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionHomeomorphismGroup X := by
  have s1 : TopologyByExample.TorsionHomeomorphismGroup Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.TorsionHomeomorphismGroup Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_torsionHomeomorphismGroup :
        TopologyByExample.TorsionHomeomorphismGroup Empty)
    have v_torsion_homeomorphism_group : TopologyByExample.TorsionHomeomorphismGroup Empty := (i_1
      v_subsingleton)
    exact v_torsion_homeomorphism_group
  have s2 : TopologyByExample.TorsionHomeomorphismGroup Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.TorsionHomeomorphismGroup Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_torsionHomeomorphismGroup :
        TopologyByExample.TorsionHomeomorphismGroup Unit)
    have v_torsion_homeomorphism_group : TopologyByExample.TorsionHomeomorphismGroup Unit := (i_1
      v_subsingleton)
    exact v_torsion_homeomorphism_group
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.torsionHomeomorphismGroup_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.torsionHomeomorphismGroup_iff h.some).2 s2
private theorem clause882 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TorsionHomeomorphismGroup X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule882 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies882 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨133, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause882 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule883 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TotallyDisconnectedSpace X := by
  have s1 : TotallyDisconnectedSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have v_homogeneous : TopologyByExample.HomogeneousSpace Empty :=
      TopologyByExample.PolishSpaces.homogeneous_of_isEmpty
    have v_admits_topological_group_structure : ¬(TopologyByExample.AdmitsTopologicalGroupStructure
      Empty) := TopologyByExample.PolishSpaces.empty_not_admitsTopologicalGroupStructure
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → (TopologyByExample.HomogeneousSpace
      Empty) → (¬(TotallyDisconnectedSpace Empty)) →
      TopologyByExample.AdmitsTopologicalGroupStructure Empty := by
      intro h1 h2 h3
      exact
        (PolishSpaces.admitsTopologicalGroupStructure_of_embeddableInRealLine_homogeneous
        h3 : TopologyByExample.AdmitsTopologicalGroupStructure Empty)
    have v_totally_disconnected : TotallyDisconnectedSpace Empty := Classical.byContradiction fun
      hj ↦ v_admits_topological_group_structure (i_1 v_embeddable_in_real_line v_homogeneous hj)
    exact v_totally_disconnected
  have s2 : TotallyDisconnectedSpace Unit := by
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
    have v_rigid : TopologyByExample.RigidSpace Unit :=
      TopologyByExample.PolishSpaces.rigid_of_subsingleton
    have i_2 : (TopologyByExample.EmbeddableInRealLine Unit) → (¬(TopologyByExample.PunctiformSpace
      Unit)) → ¬(TopologyByExample.RigidSpace Unit) := by
      intro h1 h2
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_not_punctiform_not_rigid h2 :
        ¬(TopologyByExample.RigidSpace Unit))
    have v_punctiform : TopologyByExample.PunctiformSpace Unit := Classical.byContradiction fun hj
      ↦ (i_2 v_embeddable_in_real_line hj) v_rigid
    have i_3 : (CompactSpace Unit) → (TopologyByExample.PunctiformSpace Unit) →
      TotallyDisconnectedSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.compact_punctiform_totallyDisconnected : TotallyDisconnectedSpace
        Unit)
    have v_totally_disconnected : TotallyDisconnectedSpace Unit := (i_3 v_compact v_punctiform)
    exact v_totally_disconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.totallyDisconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.totallyDisconnectedSpace_iff h.some).2 s2
private theorem clause883 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TotallyDisconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule883 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies883 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause883 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule884 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TotallyPathDisconnectedSpace X := by
  have s1 : TopologyByExample.TotallyPathDisconnectedSpace Empty := by
    have v_punctiform : TopologyByExample.PunctiformSpace Empty :=
      TopologyByExample.PolishSpaces.punctiform_of_isEmpty
    have i_1 : (TopologyByExample.PunctiformSpace Empty) →
      TopologyByExample.TotallyPathDisconnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.punctiform_totallyPathDisconnected :
        TopologyByExample.TotallyPathDisconnectedSpace Empty)
    have v_totally_path_disconnected : TopologyByExample.TotallyPathDisconnectedSpace Empty := (i_1
      v_punctiform)
    exact v_totally_path_disconnected
  have s2 : TopologyByExample.TotallyPathDisconnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.BiconnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.BiconnectedSpace Unit)
    have v_biconnected : TopologyByExample.BiconnectedSpace Unit := (i_1 v_subsingleton)
    have v_cw_complex : TopologyByExample.CWComplexSpace Unit :=
      TopologyByExample.CWManifolds.unit_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Unit) → T2Space Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_t2 : T2Space Unit)
    have v_t2 : T2Space Unit := (i_2 v_cw_complex)
    have i_3 : (TopologyByExample.BiconnectedSpace Unit) → (T2Space Unit) →
      TopologyByExample.TotallyPathDisconnectedSpace Unit := by
      intro h1 h2
      exact (TopologyByExample.BiconnectedSpace.totallyPathDisconnectedSpace :
        TopologyByExample.TotallyPathDisconnectedSpace Unit)
    have v_totally_path_disconnected : TopologyByExample.TotallyPathDisconnectedSpace Unit := (i_3
      v_biconnected v_t2)
    exact v_totally_path_disconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.totallyPathDisconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.totallyPathDisconnectedSpace_iff h.some).2 s2
private theorem clause884 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule884 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies884 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨135, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause884 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule885 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TotallySeparatedSpace X := by
  have s1 : TotallySeparatedSpace Empty := by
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
    exact v_totally_separated
  have s2 : TotallySeparatedSpace Unit := by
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
    exact v_totally_separated
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.totallySeparatedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.totallySeparatedSpace_iff h.some).2 s2
private theorem clause885 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TotallySeparatedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule885 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies885 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨136, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause885 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule886 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TrivialFirstHomologySpace X := by
  have s1 : TopologyByExample.TrivialFirstHomologySpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.TrivialFirstHomologySpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_trivialFirstHomology :
        TopologyByExample.TrivialFirstHomologySpace Empty)
    have v_trivial_first_homology : TopologyByExample.TrivialFirstHomologySpace Empty := (i_1
      v_subsingleton)
    exact v_trivial_first_homology
  have s2 : TopologyByExample.TrivialFirstHomologySpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.TrivialFirstHomologySpace Unit := by
      intro h1
      exact (TopologyByExample.CWComplexes.subsingleton_trivialFirstHomology :
        TopologyByExample.TrivialFirstHomologySpace Unit)
    have v_trivial_first_homology : TopologyByExample.TrivialFirstHomologySpace Unit := (i_1
      v_subsingleton)
    exact v_trivial_first_homology
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.trivialFirstHomologySpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.trivialFirstHomologySpace_iff h.some).2 s2
private theorem clause886 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.TrivialFirstHomologySpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule886 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies886 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨137, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause886 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule887 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.UltraconnectedSpace X := by
  have s1 : TopologyByExample.UltraconnectedSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → IndiscreteTopology Empty := by
      intro h1
      exact (inferInstance : IndiscreteTopology Empty)
    have v_indiscrete : IndiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Empty) → TopologyByExample.UltraconnectedSpace Empty := by
      intro h1
      exact (inferInstance : TopologyByExample.UltraconnectedSpace Empty)
    have v_ultraconnected : TopologyByExample.UltraconnectedSpace Empty := (i_2 v_indiscrete)
    exact v_ultraconnected
  have s2 : TopologyByExample.UltraconnectedSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (IndiscreteTopology Unit) → TopologyByExample.UltraconnectedSpace Unit := by
      intro h1
      exact (inferInstance : TopologyByExample.UltraconnectedSpace Unit)
    have v_ultraconnected : TopologyByExample.UltraconnectedSpace Unit := (i_2 v_indiscrete)
    exact v_ultraconnected
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.ultraconnectedSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.ultraconnectedSpace_iff h.some).2 s2
private theorem clause887 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.UltraconnectedSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule887 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies887 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨138, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause887 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule888 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.UniqueSequentialLimitsSpace X := by
  have s1 : TopologyByExample.UniqueSequentialLimitsSpace Empty := by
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
    have i_3 : (TopologyByExample.KCSpace Empty) → TopologyByExample.UniqueSequentialLimitsSpace
      Empty := by
      intro h1
      exact (TopologyByExample.uniqueSequentialLimitsSpace_of_kcSpace :
        TopologyByExample.UniqueSequentialLimitsSpace Empty)
    have v_unique_sequential_limits : TopologyByExample.UniqueSequentialLimitsSpace Empty := (i_3
      v_kc_space)
    exact v_unique_sequential_limits
  have s2 : TopologyByExample.UniqueSequentialLimitsSpace Unit := by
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
    have i_3 : (TopologyByExample.KCSpace Unit) → TopologyByExample.UniqueSequentialLimitsSpace
      Unit := by
      intro h1
      exact (TopologyByExample.uniqueSequentialLimitsSpace_of_kcSpace :
        TopologyByExample.UniqueSequentialLimitsSpace Unit)
    have v_unique_sequential_limits : TopologyByExample.UniqueSequentialLimitsSpace Unit := (i_3
      v_kc_space)
    exact v_unique_sequential_limits
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.uniqueSequentialLimitsSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.uniqueSequentialLimitsSpace_iff h.some).2 s2
private theorem clause888 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.UniqueSequentialLimitsSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule888 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies888 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause888 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule889 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.UniquelyHomogeneousSpace X := by
  have s1 : TopologyByExample.UniquelyHomogeneousSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → TopologyByExample.UniquelyHomogeneousSpace Empty := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_uniquelyHomogeneousSpace :
        TopologyByExample.UniquelyHomogeneousSpace Empty)
    have v_uniquely_homogeneous : TopologyByExample.UniquelyHomogeneousSpace Empty := (i_1
      v_subsingleton)
    exact v_uniquely_homogeneous
  have s2 : TopologyByExample.UniquelyHomogeneousSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → TopologyByExample.UniquelyHomogeneousSpace Unit := by
      intro h1
      exact (TopologyByExample.HomeoGroups.subsingleton_uniquelyHomogeneousSpace :
        TopologyByExample.UniquelyHomogeneousSpace Unit)
    have v_uniquely_homogeneous : TopologyByExample.UniquelyHomogeneousSpace Unit := (i_1
      v_subsingleton)
    exact v_uniquely_homogeneous
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.uniquelyHomogeneousSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.uniquelyHomogeneousSpace_iff h.some).2 s2
private theorem clause889 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.UniquelyHomogeneousSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule889 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies889 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨140, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause889 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule890 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    T25Space X := by
  have s1 : T25Space Empty := by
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
    have i_4 : (TotallySeparatedSpace Empty) → T25Space Empty := by
      intro h1
      exact (inferInstance : T25Space Empty)
    have v_urysohn : T25Space Empty := (i_4 v_totally_separated)
    exact v_urysohn
  have s2 : T25Space Unit := by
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
    have i_5 : (TotallySeparatedSpace Unit) → T25Space Unit := by
      intro h1
      exact (inferInstance : T25Space Unit)
    have v_urysohn : T25Space Unit := (i_5 v_totally_separated)
    exact v_urysohn
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.t25Space_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.t25Space_iff h.some).2 s2
private theorem clause890 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨ (T25Space X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule890 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies890 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨141, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause890 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule891 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.WeaklyInfiniteDimensionalSpace X := by
  have s1 : TopologyByExample.WeaklyInfiniteDimensionalSpace Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have v_cw_complex : TopologyByExample.CWComplexSpace Empty :=
      TopologyByExample.empty_cwComplexSpace
    have i_2 : (TopologyByExample.CWComplexSpace Empty) → LocallyConnectedSpace Empty := by
      intro h1
      exact (TopologyByExample.CWComplexes.cw_locallyConnected : LocallyConnectedSpace Empty)
    have v_locally_connected : LocallyConnectedSpace Empty := (i_2 v_cw_complex)
    have v_nowhere_locally_compact : TopologyByExample.NowhereLocallyCompactSpace Empty :=
      TopologyByExample.PolishSpaces.nowhereLocallyCompact_of_isEmpty
    have i_3 : (TopologyByExample.EmbeddableInRealLine Empty) →
      (TopologyByExample.NowhereLocallyCompactSpace Empty) → ZeroDimensionalSpace Empty := by
      intro h1 h2
      exact
        (TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional
        : ZeroDimensionalSpace Empty)
    have v_zero_dimensional : ZeroDimensionalSpace Empty := (i_3 v_embeddable_in_real_line
      v_nowhere_locally_compact)
    have i_4 : (LocallyConnectedSpace Empty) → (ZeroDimensionalSpace Empty) → PerfectlyNormalSpace
      Empty := by
      intro h1 h2
      exact (TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional :
        PerfectlyNormalSpace Empty)
    have v_perfectly_normal : PerfectlyNormalSpace Empty := (i_4 v_locally_connected
      v_zero_dimensional)
    have i_5 : (PerfectlyNormalSpace Empty) → CompletelyNormalSpace Empty := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Empty)
    have v_completely_normal : CompletelyNormalSpace Empty := (i_5 v_perfectly_normal)
    have i_6 : (TopologyByExample.EmbeddableInRealLine Empty) →
      TopologyByExample.CountableDimensionalSpace Empty := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_countableDimensional :
        TopologyByExample.CountableDimensionalSpace Empty)
    have v_countable_dimensional : TopologyByExample.CountableDimensionalSpace Empty := (i_6
      v_embeddable_in_real_line)
    have i_7 : (SecondCountableTopology Empty) → (CompletelyNormalSpace Empty) →
      (TopologyByExample.CountableDimensionalSpace Empty) →
      TopologyByExample.WeaklyInfiniteDimensionalSpace Empty := by
      intro h1 h2 h3
      exact
        (countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional
        : TopologyByExample.WeaklyInfiniteDimensionalSpace Empty)
    have v_weakly_infinite_dimensional : TopologyByExample.WeaklyInfiniteDimensionalSpace Empty :=
      (i_7 v_second_countable v_completely_normal v_countable_dimensional)
    exact v_weakly_infinite_dimensional
  have s2 : TopologyByExample.WeaklyInfiniteDimensionalSpace Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_2 : (Subsingleton Unit) → IndiscreteTopology Unit := by
      intro h1
      exact (inferInstance : IndiscreteTopology Unit)
    have v_indiscrete : IndiscreteTopology Unit := (i_2 v_subsingleton)
    have i_3 : (IndiscreteTopology Unit) → PerfectlyNormalSpace Unit := by
      intro h1
      exact (TopologyByExample.IndiscreteTopology.perfectlyNormalSpace : PerfectlyNormalSpace Unit)
    have v_perfectly_normal : PerfectlyNormalSpace Unit := (i_3 v_indiscrete)
    have i_4 : (PerfectlyNormalSpace Unit) → CompletelyNormalSpace Unit := by
      intro h1
      exact (inferInstance : CompletelyNormalSpace Unit)
    have v_completely_normal : CompletelyNormalSpace Unit := (i_4 v_perfectly_normal)
    have i_5 : (TopologyByExample.EmbeddableInRealLine Unit) →
      TopologyByExample.CountableDimensionalSpace Unit := by
      intro h1
      exact (TopologyByExample.PolishSpaces.embeddableInRealLine_countableDimensional :
        TopologyByExample.CountableDimensionalSpace Unit)
    have v_countable_dimensional : TopologyByExample.CountableDimensionalSpace Unit := (i_5
      v_embeddable_in_real_line)
    have i_6 : (SecondCountableTopology Unit) → (CompletelyNormalSpace Unit) →
      (TopologyByExample.CountableDimensionalSpace Unit) →
      TopologyByExample.WeaklyInfiniteDimensionalSpace Unit := by
      intro h1 h2 h3
      exact
        (countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional
        : TopologyByExample.WeaklyInfiniteDimensionalSpace Unit)
    have v_weakly_infinite_dimensional : TopologyByExample.WeaklyInfiniteDimensionalSpace Unit :=
      (i_6 v_second_countable v_completely_normal v_countable_dimensional)
    exact v_weakly_infinite_dimensional
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.weaklyInfiniteDimensionalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.weaklyInfiniteDimensionalSpace_iff h.some).2 s2
private theorem clause891 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.WeaklyInfiniteDimensionalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule891 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies891 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨142, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause891 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule892 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    WeaklyLocallyCompactSpace X := by
  have s1 : WeaklyLocallyCompactSpace Empty := by
    have v_subsingleton : Subsingleton Empty := inferInstance
    have i_1 : (Subsingleton Empty) → DiscreteTopology Empty := by
      intro h1
      exact (inferInstance : DiscreteTopology Empty)
    have v_discrete : DiscreteTopology Empty := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Empty) → WeaklyLocallyCompactSpace Empty := by
      intro h1
      exact (inferInstance : WeaklyLocallyCompactSpace Empty)
    have v_weakly_locally_compact : WeaklyLocallyCompactSpace Empty := (i_2 v_discrete)
    exact v_weakly_locally_compact
  have s2 : WeaklyLocallyCompactSpace Unit := by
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
    have i_2 : (CompactSpace Unit) → WeaklyLocallyCompactSpace Unit := by
      intro h1
      exact (inferInstance : WeaklyLocallyCompactSpace Unit)
    have v_weakly_locally_compact : WeaklyLocallyCompactSpace Unit := (i_2 v_compact)
    exact v_weakly_locally_compact
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.weaklyLocallyCompactSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.weaklyLocallyCompactSpace_iff h.some).2 s2
private theorem clause892 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (WeaklyLocallyCompactSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule892 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies892 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause892 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule893 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.WeightAtMostContinuum X := by
  have s1 : TopologyByExample.WeightAtMostContinuum Empty := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Empty :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_isEmpty
    have i_1 : (TopologyByExample.EmbeddableInRealLine Empty) → SecondCountableTopology Empty := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Empty)
    have v_second_countable : SecondCountableTopology Empty := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Empty) → TopologyByExample.WeightAtMostContinuum Empty := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_weightAtMostContinuum :
        TopologyByExample.WeightAtMostContinuum Empty)
    have v_weight_at_most_c : TopologyByExample.WeightAtMostContinuum Empty := (i_2
      v_second_countable)
    exact v_weight_at_most_c
  have s2 : TopologyByExample.WeightAtMostContinuum Unit := by
    have v_embeddable_in_real_line : TopologyByExample.EmbeddableInRealLine Unit :=
      TopologyByExample.PolishSpaces.embeddableInRealLine_of_subsingleton
    have i_1 : (TopologyByExample.EmbeddableInRealLine Unit) → SecondCountableTopology Unit := by
      intro h1
      exact (TopologyByExample.embeddableInRealLine_secondCountable : SecondCountableTopology Unit)
    have v_second_countable : SecondCountableTopology Unit := (i_1 v_embeddable_in_real_line)
    have i_2 : (SecondCountableTopology Unit) → TopologyByExample.WeightAtMostContinuum Unit := by
      intro h1
      exact (TopologyByExample.CompactHausdorff.secondCountable_weightAtMostContinuum :
        TopologyByExample.WeightAtMostContinuum Unit)
    have v_weight_at_most_c : TopologyByExample.WeightAtMostContinuum Unit := (i_2
      v_second_countable)
    exact v_weight_at_most_c
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.weightAtMostContinuum_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.weightAtMostContinuum_iff h.some).2 s2
private theorem clause893 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.WeightAtMostContinuum X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule893 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies893 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause893 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule894 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.WellFilteredSpace X := by
  have s1 : TopologyByExample.WellFilteredSpace Empty := by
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
    have i_3 : (TopologyByExample.KCSpace Empty) → TopologyByExample.WellFilteredSpace Empty := by
      intro h1
      exact (TopologyByExample.wellFilteredSpace_of_kcSpace : TopologyByExample.WellFilteredSpace
        Empty)
    have v_well_filtered : TopologyByExample.WellFilteredSpace Empty := (i_3 v_kc_space)
    exact v_well_filtered
  have s2 : TopologyByExample.WellFilteredSpace Unit := by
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
    have i_3 : (TopologyByExample.KCSpace Unit) → TopologyByExample.WellFilteredSpace Unit := by
      intro h1
      exact (TopologyByExample.wellFilteredSpace_of_kcSpace : TopologyByExample.WellFilteredSpace
        Unit)
    have v_well_filtered : TopologyByExample.WellFilteredSpace Unit := (i_3 v_kc_space)
    exact v_well_filtered
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.wellFilteredSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.wellFilteredSpace_iff h.some).2 s2
private theorem clause894 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (TopologyByExample.WellFilteredSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule894 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies894 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause894 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule895 (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    ZeroDimensionalSpace X := by
  have s1 : ZeroDimensionalSpace Empty := by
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
    exact v_zero_dimensional
  have s2 : ZeroDimensionalSpace Unit := by
    have v_subsingleton : Subsingleton Unit := inferInstance
    have i_1 : (Subsingleton Unit) → DiscreteTopology Unit := by
      intro h1
      exact (inferInstance : DiscreteTopology Unit)
    have v_discrete : DiscreteTopology Unit := (i_1 v_subsingleton)
    have i_2 : (DiscreteTopology Unit) → ZeroDimensionalSpace Unit := by
      intro h1
      exact (inferInstance : ZeroDimensionalSpace Unit)
    have v_zero_dimensional : ZeroDimensionalSpace Unit := (i_2 v_discrete)
    exact v_zero_dimensional
  rcases TopologyByExample.nonempty_homeomorph_empty_or_unit_of_subsingleton (X := X) with h | h
  · exact (TopologyByExample.Homeomorph.zeroDimensionalSpace_iff h.some).2 s1
  · exact (TopologyByExample.Homeomorph.zeroDimensionalSpace_iff h.some).2 s2
private theorem clause895 (X : Type u) [TopologicalSpace X] : ¬(Subsingleton X) ∨
    (ZeroDimensionalSpace X) :=
  (Classical.em (Subsingleton X)).elim (fun h0 ↦ Or.inr (@rule895 X ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies895 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause895 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule896 (X : Type u) [TopologicalSpace X] : (¬(FirstCountableTopology X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause896 (X : Type u) [TopologicalSpace X] : (FirstCountableTopology X) ∨
    (Nonempty X) :=
  (Classical.em (FirstCountableTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule896 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies896 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause896 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule897 (X : Type u) [TopologicalSpace X] : (¬(SecondCountableTopology X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause897 (X : Type u) [TopologicalSpace X] : (SecondCountableTopology X) ∨
    (Nonempty X) :=
  (Classical.em (SecondCountableTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule897 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies897 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause897 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule898 (X : Type u) [TopologicalSpace X] : (¬(TopologicalSpace.SeparableSpace X))
    → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause898 (X : Type u) [TopologicalSpace X] : (TopologicalSpace.SeparableSpace X)
    ∨ (Nonempty X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule898 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies898 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause898 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule899 (X : Type u) [TopologicalSpace X] : (¬(LindelofSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause899 (X : Type u) [TopologicalSpace X] : (LindelofSpace X) ∨ (Nonempty X) :=
  (Classical.em (LindelofSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule899 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies899 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause899 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule900 (X : Type u) [TopologicalSpace X] : (¬(TopologicalSpace.MetrizableSpace
    X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause900 (X : Type u) [TopologicalSpace X] : (TopologicalSpace.MetrizableSpace X)
    ∨ (Nonempty X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule900 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies900 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause900 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule901 (X : Type u) [TopologicalSpace X] : (¬(T2Space X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause901 (X : Type u) [TopologicalSpace X] : (T2Space X) ∨ (Nonempty X) :=
  (Classical.em (T2Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule901 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies901 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause901 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule902 (X : Type u) [TopologicalSpace X] : (¬(CompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause902 (X : Type u) [TopologicalSpace X] : (CompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (CompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule902 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies902 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause902 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule903 (X : Type u) [TopologicalSpace X] : (¬(SigmaCompactSpace X)) → (Nonempty
    X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause903 (X : Type u) [TopologicalSpace X] : (SigmaCompactSpace X) ∨ (Nonempty X)
    :=
  (Classical.em (SigmaCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule903 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies903 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause903 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule904 (X : Type u) [TopologicalSpace X] : (¬(CountablyCompactSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause904 (X : Type u) [TopologicalSpace X] : (CountablyCompactSpace X) ∨
    (Nonempty X) :=
  (Classical.em (CountablyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule904 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies904 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause904 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule905 (X : Type u) [TopologicalSpace X] : (¬(SeqCompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause905 (X : Type u) [TopologicalSpace X] : (SeqCompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (SeqCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule905 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies905 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨115, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause905 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule906 (X : Type u) [TopologicalSpace X] : (¬(WeaklyLocallyCompactSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause906 (X : Type u) [TopologicalSpace X] : (WeaklyLocallyCompactSpace X) ∨
    (Nonempty X) :=
  (Classical.em (WeaklyLocallyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule906 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies906 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨143, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause906 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule907 (X : Type u) [TopologicalSpace X] : (¬(T0Space X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause907 (X : Type u) [TopologicalSpace X] : (T0Space X) ∨ (Nonempty X) :=
  (Classical.em (T0Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule907 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies907 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause907 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule908 (X : Type u) [TopologicalSpace X] : (¬(T1Space X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause908 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨ (Nonempty X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule908 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies908 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause908 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule909 (X : Type u) [TopologicalSpace X] : (¬(T25Space X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause909 (X : Type u) [TopologicalSpace X] : (T25Space X) ∨ (Nonempty X) :=
  (Classical.em (T25Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule909 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies909 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨141, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause909 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule910 (X : Type u) [TopologicalSpace X] : (¬(RegularSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause910 (X : Type u) [TopologicalSpace X] : (RegularSpace X) ∨ (Nonempty X) :=
  (Classical.em (RegularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule910 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies910 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause910 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule911 (X : Type u) [TopologicalSpace X] : (¬(CompletelyRegularSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause911 (X : Type u) [TopologicalSpace X] : (CompletelyRegularSpace X) ∨
    (Nonempty X) :=
  (Classical.em (CompletelyRegularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule911 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies911 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause911 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule912 (X : Type u) [TopologicalSpace X] : (¬(NormalSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause912 (X : Type u) [TopologicalSpace X] : (NormalSpace X) ∨ (Nonempty X) :=
  (Classical.em (NormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule912 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies912 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause912 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule913 (X : Type u) [TopologicalSpace X] : (¬(CompletelyNormalSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause913 (X : Type u) [TopologicalSpace X] : (CompletelyNormalSpace X) ∨
    (Nonempty X) :=
  (Classical.em (CompletelyNormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule913 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies913 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨25, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause913 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule914 (X : Type u) [TopologicalSpace X] : (¬(PerfectlyNormalSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause914 (X : Type u) [TopologicalSpace X] : (PerfectlyNormalSpace X) ∨ (Nonempty
    X) :=
  (Classical.em (PerfectlyNormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule914 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies914 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨99, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause914 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule915 (X : Type u) [TopologicalSpace X] : (¬(PreconnectedSpace X)) → (Nonempty
    X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause915 (X : Type u) [TopologicalSpace X] : (PreconnectedSpace X) ∨ (Nonempty X)
    :=
  (Classical.em (PreconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule915 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies915 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause915 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule916 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.PathPreconnectedSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause916 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.PathPreconnectedSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule916
    X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies916 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause916 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule917 (X : Type u) [TopologicalSpace X] : (¬(LocallyConnectedSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause917 (X : Type u) [TopologicalSpace X] : (LocallyConnectedSpace X) ∨
    (Nonempty X) :=
  (Classical.em (LocallyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule917 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies917 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause917 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule918 (X : Type u) [TopologicalSpace X] : (¬(LocallyPathConnectedSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause918 (X : Type u) [TopologicalSpace X] : (LocallyPathConnectedSpace X) ∨
    (Nonempty X) :=
  (Classical.em (LocallyPathConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule918 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies918 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨87, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause918 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule919 (X : Type u) [TopologicalSpace X] : (¬(TotallyDisconnectedSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause919 (X : Type u) [TopologicalSpace X] : (TotallyDisconnectedSpace X) ∨
    (Nonempty X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule919 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies919 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause919 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule920 (X : Type u) [TopologicalSpace X] : (¬(TotallySeparatedSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause920 (X : Type u) [TopologicalSpace X] : (TotallySeparatedSpace X) ∨
    (Nonempty X) :=
  (Classical.em (TotallySeparatedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule920 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies920 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause920 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule921 (X : Type u) [TopologicalSpace X] : (¬(ZeroDimensionalSpace X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause921 (X : Type u) [TopologicalSpace X] : (ZeroDimensionalSpace X) ∨ (Nonempty
    X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule921 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies921 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause921 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule922 (X : Type u) [TopologicalSpace X] : (¬(∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s))) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause922 (X : Type u) [TopologicalSpace X] : (∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) ∨ (Nonempty X) :=
  (Classical.em (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s))).elim Or.inl (fun h0 ↦ Or.inr
    (@rule922 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies922 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨81, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause922 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule923 (X : Type u) [TopologicalSpace X] : (¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen
    s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause923 (X : Type u) [TopologicalSpace X] : (∀ S : Set (Set X), (∀ s ∈ S, IsOpen
    s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ (Nonempty X) :=
  (Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim Or.inl (fun h0 ↦ Or.inr (@rule923 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies923 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨32, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause923 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule924 (X : Type u) [TopologicalSpace X] : (¬(DiscreteTopology X)) → (Nonempty X)
    :=
  fun h ↦ by nonempty_of_literal h
private theorem clause924 (X : Type u) [TopologicalSpace X] : (DiscreteTopology X) ∨ (Nonempty X) :=
  (Classical.em (DiscreteTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule924 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies924 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause924 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule925 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.FunctionallyHausdorffSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause925 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.FunctionallyHausdorffSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.FunctionallyHausdorffSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule925 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies925 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨65, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause925 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule926 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.SemiregularSpace
    X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause926 (X : Type u) [TopologicalSpace X] : (TopologyByExample.SemiregularSpace
    X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.SemiregularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule926 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies926 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨112, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause926 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule927 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.PseudocompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause927 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.PseudocompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.PseudocompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule927 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies927 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨100, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause927 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule928 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.LocallyRelativelyCompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause928 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.LocallyRelativelyCompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.LocallyRelativelyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule928 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies928 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨88, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause928 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule929 (X : Type u) [TopologicalSpace X] : (¬(SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause929 (X : Type u) [TopologicalSpace X] : (SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule929 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies929 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨118, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause929 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule930 (X : Type u) [TopologicalSpace X] : (¬(ParacompactSpace X)) → (Nonempty X)
    :=
  fun h ↦ by nonempty_of_literal h
private theorem clause930 (X : Type u) [TopologicalSpace X] : (ParacompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (ParacompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule930 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies930 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause930 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule931 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.CountablyParacompactSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause931 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.CountablyParacompactSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.CountablyParacompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule931 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies931 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨41, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause931 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule932 (X : Type u) [TopologicalSpace X] : (¬(PreirreducibleSpace X)) → (Nonempty
    X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause932 (X : Type u) [TopologicalSpace X] : (PreirreducibleSpace X) ∨ (Nonempty
    X) :=
  (Classical.em (PreirreducibleSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule932 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies932 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause932 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule933 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.UltraconnectedSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause933 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.UltraconnectedSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule933 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies933 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause933 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule934 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.StronglyConnectedSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause934 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.StronglyConnectedSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule934 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies934 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause934 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule935 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.TotallyPathDisconnectedSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause935 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule935 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies935 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨135, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause935 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule936 (X : Type u) [TopologicalSpace X] : (¬(ExtremallyDisconnected X)) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause936 (X : Type u) [TopologicalSpace X] : (ExtremallyDisconnected X) ∨
    (Nonempty X) :=
  (Classical.em (ExtremallyDisconnected X)).elim Or.inl (fun h0 ↦ Or.inr (@rule936 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies936 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause936 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule937 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.ScatteredSpace
    X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause937 (X : Type u) [TopologicalSpace X] : (TopologyByExample.ScatteredSpace X)
    ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule937 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies937 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause937 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule938 (X : Type u) [TopologicalSpace X] :
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause938 (X : Type u) [TopologicalSpace X] :
    (TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule938 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies938 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause938 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule939 (X : Type u) [TopologicalSpace X] : ((¬ IsMeagre (Set.univ : Set X))) →
    (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause939 (X : Type u) [TopologicalSpace X] : ¬(¬ IsMeagre (Set.univ : Set X)) ∨
    (Nonempty X) :=
  (Classical.em (¬ IsMeagre (Set.univ : Set X))).elim (fun h0 ↦ Or.inr (@rule939 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies939 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨110, of_decide_eq_true rfl⟩,
    false), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause939 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule940 (X : Type u) [TopologicalSpace X] : (¬(AlexandrovDiscrete X)) → (Nonempty
    X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause940 (X : Type u) [TopologicalSpace X] : (AlexandrovDiscrete X) ∨ (Nonempty
    X) :=
  (Classical.em (AlexandrovDiscrete X)).elim Or.inl (fun h0 ↦ Or.inr (@rule940 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies940 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause940 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule941 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.HereditarilyConnectedSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause941 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.HereditarilyConnectedSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule941 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies941 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause941 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule942 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.AnticompactSpace
    X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause942 (X : Type u) [TopologicalSpace X] : (TopologyByExample.AnticompactSpace
    X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule942 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies942 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause942 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule943 (X : Type u) [TopologicalSpace X] :
    ((TopologyByExample.AlmostDiscreteSpace X)) → (Nonempty X) :=
  fun h ↦ by nonempty_of_literal h
private theorem clause943 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (Nonempty X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule943 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies943 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨147, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause943 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule944 (X : Type u) [TopologicalSpace X] : (¬(FirstCountableTopology X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause944 (X : Type u) [TopologicalSpace X] : (FirstCountableTopology X) ∨
    (Nontrivial X) :=
  (Classical.em (FirstCountableTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule944 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies944 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨60, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause944 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule945 (X : Type u) [TopologicalSpace X] : (¬(SecondCountableTopology X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause945 (X : Type u) [TopologicalSpace X] : (SecondCountableTopology X) ∨
    (Nontrivial X) :=
  (Classical.em (SecondCountableTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule945 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies945 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨111, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause945 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule946 (X : Type u) [TopologicalSpace X] : (¬(TopologicalSpace.SeparableSpace X))
    → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause946 (X : Type u) [TopologicalSpace X] : (TopologicalSpace.SeparableSpace X)
    ∨ (Nontrivial X) :=
  (Classical.em (TopologicalSpace.SeparableSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule946 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies946 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨113, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause946 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule947 (X : Type u) [TopologicalSpace X] : (¬(LindelofSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause947 (X : Type u) [TopologicalSpace X] : (LindelofSpace X) ∨ (Nontrivial X) :=
  (Classical.em (LindelofSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule947 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies947 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨82, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause947 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule948 (X : Type u) [TopologicalSpace X] : (¬(TopologicalSpace.MetrizableSpace
    X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause948 (X : Type u) [TopologicalSpace X] : (TopologicalSpace.MetrizableSpace X)
    ∨ (Nontrivial X) :=
  (Classical.em (TopologicalSpace.MetrizableSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule948 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies948 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨90, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause948 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule949 (X : Type u) [TopologicalSpace X] : (¬(T2Space X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause949 (X : Type u) [TopologicalSpace X] : (T2Space X) ∨ (Nontrivial X) :=
  (Classical.em (T2Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule949 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies949 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨130, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause949 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule950 (X : Type u) [TopologicalSpace X] : (¬(CompactSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause950 (X : Type u) [TopologicalSpace X] : (CompactSpace X) ∨ (Nontrivial X) :=
  (Classical.em (CompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule950 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies950 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨22, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause950 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule951 (X : Type u) [TopologicalSpace X] : (¬(SigmaCompactSpace X)) → (Nontrivial
    X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause951 (X : Type u) [TopologicalSpace X] : (SigmaCompactSpace X) ∨ (Nontrivial
    X) :=
  (Classical.em (SigmaCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule951 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies951 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨117, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause951 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule952 (X : Type u) [TopologicalSpace X] : (¬(CountablyCompactSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause952 (X : Type u) [TopologicalSpace X] : (CountablyCompactSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (CountablyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule952 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies952 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨39, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause952 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule953 (X : Type u) [TopologicalSpace X] : (¬(SeqCompactSpace X)) → (Nontrivial
    X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause953 (X : Type u) [TopologicalSpace X] : (SeqCompactSpace X) ∨ (Nontrivial X)
    :=
  (Classical.em (SeqCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule953 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies953 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨115, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause953 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule954 (X : Type u) [TopologicalSpace X] : (¬(WeaklyLocallyCompactSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause954 (X : Type u) [TopologicalSpace X] : (WeaklyLocallyCompactSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (WeaklyLocallyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule954 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies954 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨143, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause954 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule955 (X : Type u) [TopologicalSpace X] : (¬(T0Space X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause955 (X : Type u) [TopologicalSpace X] : (T0Space X) ∨ (Nontrivial X) :=
  (Classical.em (T0Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule955 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies955 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨128, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause955 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule956 (X : Type u) [TopologicalSpace X] : (¬(T1Space X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause956 (X : Type u) [TopologicalSpace X] : (T1Space X) ∨ (Nontrivial X) :=
  (Classical.em (T1Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule956 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies956 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause956 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule957 (X : Type u) [TopologicalSpace X] : (¬(T25Space X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause957 (X : Type u) [TopologicalSpace X] : (T25Space X) ∨ (Nontrivial X) :=
  (Classical.em (T25Space X)).elim Or.inl (fun h0 ↦ Or.inr (@rule957 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies957 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨141, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause957 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule958 (X : Type u) [TopologicalSpace X] : (¬(RegularSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause958 (X : Type u) [TopologicalSpace X] : (RegularSpace X) ∨ (Nontrivial X) :=
  (Classical.em (RegularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule958 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies958 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨106, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause958 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule959 (X : Type u) [TopologicalSpace X] : (¬(CompletelyRegularSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause959 (X : Type u) [TopologicalSpace X] : (CompletelyRegularSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (CompletelyRegularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule959 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies959 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨26, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause959 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule960 (X : Type u) [TopologicalSpace X] : (¬(NormalSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause960 (X : Type u) [TopologicalSpace X] : (NormalSpace X) ∨ (Nontrivial X) :=
  (Classical.em (NormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule960 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies960 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨92, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause960 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule961 (X : Type u) [TopologicalSpace X] : (¬(CompletelyNormalSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause961 (X : Type u) [TopologicalSpace X] : (CompletelyNormalSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (CompletelyNormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule961 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies961 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨25, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause961 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule962 (X : Type u) [TopologicalSpace X] : (¬(PerfectlyNormalSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause962 (X : Type u) [TopologicalSpace X] : (PerfectlyNormalSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (PerfectlyNormalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule962 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies962 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨99, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause962 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule963 (X : Type u) [TopologicalSpace X] : (¬(PreconnectedSpace X)) → (Nontrivial
    X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause963 (X : Type u) [TopologicalSpace X] : (PreconnectedSpace X) ∨ (Nontrivial
    X) :=
  (Classical.em (PreconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule963 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies963 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨27, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause963 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule964 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.PathPreconnectedSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause964 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.PathPreconnectedSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.PathPreconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule964
    X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies964 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨98, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause964 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule965 (X : Type u) [TopologicalSpace X] : (¬(LocallyConnectedSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause965 (X : Type u) [TopologicalSpace X] : (LocallyConnectedSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (LocallyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule965 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies965 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨86, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause965 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule966 (X : Type u) [TopologicalSpace X] : (¬(LocallyPathConnectedSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause966 (X : Type u) [TopologicalSpace X] : (LocallyPathConnectedSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (LocallyPathConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule966 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies966 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨87, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause966 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule967 (X : Type u) [TopologicalSpace X] : (¬(TotallyDisconnectedSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause967 (X : Type u) [TopologicalSpace X] : (TotallyDisconnectedSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (TotallyDisconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule967 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies967 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨134, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause967 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule968 (X : Type u) [TopologicalSpace X] : (¬(TotallySeparatedSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause968 (X : Type u) [TopologicalSpace X] : (TotallySeparatedSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (TotallySeparatedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule968 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies968 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨136, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause968 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule969 (X : Type u) [TopologicalSpace X] : (¬(ZeroDimensionalSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause969 (X : Type u) [TopologicalSpace X] : (ZeroDimensionalSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (ZeroDimensionalSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule969 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies969 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨146, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause969 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule970 (X : Type u) [TopologicalSpace X] : (¬(∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s))) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause970 (X : Type u) [TopologicalSpace X] : (∀ s : Set X, s.Infinite → ∃ x,
    AccPt x (𝓟 s)) ∨ (Nontrivial X) :=
  (Classical.em (∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s))).elim Or.inl (fun h0 ↦ Or.inr
    (@rule970 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies970 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨81, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause970 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule971 (X : Type u) [TopologicalSpace X] : (¬(∀ S : Set (Set X), (∀ s ∈ S, IsOpen
    s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause971 (X : Type u) [TopologicalSpace X] : (∀ S : Set (Set X), (∀ s ∈ S, IsOpen
    s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ∨ (Nontrivial X) :=
  (Classical.em (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
    S.Countable)).elim Or.inl (fun h0 ↦ Or.inr (@rule971 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies971 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨32, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause971 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule972 (X : Type u) [TopologicalSpace X] : (¬(DiscreteTopology X)) → (Nontrivial
    X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause972 (X : Type u) [TopologicalSpace X] : (DiscreteTopology X) ∨ (Nontrivial
    X) :=
  (Classical.em (DiscreteTopology X)).elim Or.inl (fun h0 ↦ Or.inr (@rule972 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies972 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨45, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause972 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule973 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.FunctionallyHausdorffSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause973 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.FunctionallyHausdorffSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.FunctionallyHausdorffSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule973 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies973 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨65, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause973 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule974 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.SemiregularSpace
    X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause974 (X : Type u) [TopologicalSpace X] : (TopologyByExample.SemiregularSpace
    X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.SemiregularSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule974 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies974 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨112, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause974 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule975 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.PseudocompactSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause975 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.PseudocompactSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.PseudocompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule975 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies975 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨100, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause975 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule976 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.LocallyRelativelyCompactSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause976 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.LocallyRelativelyCompactSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.LocallyRelativelyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule976 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies976 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨88, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause976 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule977 (X : Type u) [TopologicalSpace X] : (¬(SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause977 (X : Type u) [TopologicalSpace X] : (SigmaCompactSpace X ∧
    WeaklyLocallyCompactSpace X) ∨ (Nontrivial X) :=
  (Classical.em (SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule977 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies977 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨118, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause977 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule978 (X : Type u) [TopologicalSpace X] : (¬(ParacompactSpace X)) → (Nontrivial
    X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause978 (X : Type u) [TopologicalSpace X] : (ParacompactSpace X) ∨ (Nontrivial
    X) :=
  (Classical.em (ParacompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule978 X ‹TopologicalSpace X›
    h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies978 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨97, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause978 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule979 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.CountablyParacompactSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause979 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.CountablyParacompactSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.CountablyParacompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule979 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies979 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨41, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause979 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule980 (X : Type u) [TopologicalSpace X] : (¬(PreirreducibleSpace X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause980 (X : Type u) [TopologicalSpace X] : (PreirreducibleSpace X) ∨
    (Nontrivial X) :=
  (Classical.em (PreirreducibleSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule980 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies980 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨78, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause980 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule981 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.UltraconnectedSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause981 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.UltraconnectedSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.UltraconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule981 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies981 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨138, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause981 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule982 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.StronglyConnectedSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause982 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.StronglyConnectedSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.StronglyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule982 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies982 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨123, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause982 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule983 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.TotallyPathDisconnectedSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause983 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.TotallyPathDisconnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule983 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies983 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨135, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause983 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule984 (X : Type u) [TopologicalSpace X] : (¬(ExtremallyDisconnected X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause984 (X : Type u) [TopologicalSpace X] : (ExtremallyDisconnected X) ∨
    (Nontrivial X) :=
  (Classical.em (ExtremallyDisconnected X)).elim Or.inl (fun h0 ↦ Or.inr (@rule984 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies984 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨50, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause984 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule985 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.ScatteredSpace
    X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause985 (X : Type u) [TopologicalSpace X] : (TopologyByExample.ScatteredSpace X)
    ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.ScatteredSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule985 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies985 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨108, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause985 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule986 (X : Type u) [TopologicalSpace X] :
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause986 (X : Type u) [TopologicalSpace X] :
    (TopologicalSpace.IsCompletelyMetrizableSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologicalSpace.IsCompletelyMetrizableSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule986 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies986 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨24, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause986 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule987 (X : Type u) [TopologicalSpace X] : (¬(AlexandrovDiscrete X)) →
    (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause987 (X : Type u) [TopologicalSpace X] : (AlexandrovDiscrete X) ∨ (Nontrivial
    X) :=
  (Classical.em (AlexandrovDiscrete X)).elim Or.inl (fun h0 ↦ Or.inr (@rule987 X ‹TopologicalSpace
    X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies987 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨4, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause987 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule988 (X : Type u) [TopologicalSpace X] :
    (¬(TopologyByExample.HereditarilyConnectedSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause988 (X : Type u) [TopologicalSpace X] :
    (TopologyByExample.HereditarilyConnectedSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.HereditarilyConnectedSpace X)).elim Or.inl (fun h0 ↦ Or.inr
    (@rule988 X ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies988 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨72, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause988 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule989 (X : Type u) [TopologicalSpace X] : (¬(TopologyByExample.AnticompactSpace
    X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause989 (X : Type u) [TopologicalSpace X] : (TopologyByExample.AnticompactSpace
    X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.AnticompactSpace X)).elim Or.inl (fun h0 ↦ Or.inr (@rule989 X
    ‹TopologicalSpace X› h0))
/-- Verification of a clause in the topological implication table. -/
theorem satisfies989 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨6, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_true (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause989 X))
-- Retain the uniform rule signature, including topology instances for cardinality rules.

private theorem rule990 (X : Type u) [TopologicalSpace X] :
    ((TopologyByExample.AlmostDiscreteSpace X)) → (Nontrivial X) :=
  fun h ↦ by nontrivial_of_literal h
private theorem clause990 (X : Type u) [TopologicalSpace X] :
    ¬(TopologyByExample.AlmostDiscreteSpace X) ∨ (Nontrivial X) :=
  (Classical.em (TopologyByExample.AlmostDiscreteSpace X)).elim (fun h0 ↦ Or.inr (@rule990 X
    ‹TopologicalSpace X› h0)) Or.inl
/-- Verification of a clause in the topological implication table. -/
theorem satisfies990 (X : Type u) [TopologicalSpace X] : Satisfies [(⟨5, of_decide_eq_true rfl⟩,
    false), (⟨148, of_decide_eq_true rfl⟩, true)] (topologyRow X) :=
  Satisfies.cons_false (P := proposition X) (Or.imp_right (Satisfies.singleton_true (P :=
    proposition X)) (clause990 X))

end TopologyByExample.Generated.StudyTheory
