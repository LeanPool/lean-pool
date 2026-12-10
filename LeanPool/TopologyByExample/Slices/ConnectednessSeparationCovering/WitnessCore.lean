/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
import LeanPool.TopologyByExample.Axioms.TowerNumber
public import LeanPool.TopologyByExample.Operators.ClosedExtension
import LeanPool.TopologyByExample.Operators.CountablePower
import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.PointBlowUp
import LeanPool.TopologyByExample.Operators.PointwiseFunctionSpace
import LeanPool.TopologyByExample.Operators.Product
import LeanPool.TopologyByExample.Operators.ProductTransfers
import LeanPool.TopologyByExample.Operators.SmythPowerdomain
import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Operators.Wedge
import LeanPool.TopologyByExample.Operators.WedgeBlowUpCovering
import LeanPool.TopologyByExample.Spaces.CompactHausdorffBatch6ZfcEdF
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
import LeanPool.TopologyByExample.Theorems.ArcConnectedExamples
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcExampleCoverage
import LeanPool.TopologyByExample.Theorems.ArcIndiscreteProduct
import LeanPool.TopologyByExample.Theorems.ArcJoining
import LeanPool.TopologyByExample.Theorems.ArcObstructions
import LeanPool.TopologyByExample.Theorems.ArcScattered
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.AuxiliaryStudyTheorems
import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.BiconnectedProducts
import LeanPool.TopologyByExample.Theorems.BiconnectedSmallNormal
import LeanPool.TopologyByExample.Theorems.BiconnectedStrong
import LeanPool.TopologyByExample.Theorems.BiconnectedT0
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.Category
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.CccSigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.ChainFullNormality
import LeanPool.TopologyByExample.Theorems.ChartCardinality
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteContinuum
import LeanPool.TopologyByExample.Theorems.ClosedExtensionObstructions
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedAndIndiscreteTransfers
import LeanPool.TopologyByExample.Theorems.CompactBiconnectedObstructions
import LeanPool.TopologyByExample.Theorems.CompactCountablyCompact
import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore
import LeanPool.TopologyByExample.Theorems.CompactHausdorffHereditarilyParacompactTheorems
import LeanPool.TopologyByExample.Theorems.CompactHausdorffOperatorTransfers
import LeanPool.TopologyByExample.Theorems.CompactHausdorffParacompactOrderTheorems
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
import LeanPool.TopologyByExample.Theorems.CompactParacompactTransfers
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactScatteredAndT1Biconnected
import LeanPool.TopologyByExample.Theorems.Compactness
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
import LeanPool.TopologyByExample.Theorems.CompleteLocallyConnected
import LeanPool.TopologyByExample.Theorems.CompletelyNormalConnectedScattered
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.ConvexLocalArcs
import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
import LeanPool.TopologyByExample.Theorems.CountableT1Metacompact
import LeanPool.TopologyByExample.Theorems.CountablyCompactFullNormality
import LeanPool.TopologyByExample.Theorems.CountablyCompactRegular
import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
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
import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
import LeanPool.TopologyByExample.Theorems.DoubleJones
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.DowkerCompactProduct
import LeanPool.TopologyByExample.Theorems.EngelkingIntegration
import LeanPool.TopologyByExample.Theorems.ExactCardinalityTransfers
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.ExtensionBiconnected
import LeanPool.TopologyByExample.Theorems.ExtensionDispersion
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormalCountableParacompact
public import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupOperators
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.HyperconnectedMetacompact
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
import LeanPool.TopologyByExample.Theorems.IndiscreteFactorArcs
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.KatetovSequence
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LocalArcBasics
import LeanPool.TopologyByExample.Theorems.LocalArcCardinality
import LeanPool.TopologyByExample.Theorems.LocallyConnectedZeroDimensional
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MetricSigmaBasis
import LeanPool.TopologyByExample.Theorems.NagataSmirnov
import LeanPool.TopologyByExample.Theorems.NormalArcObstruction
import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.NormalParacompactScattered
import LeanPool.TopologyByExample.Theorems.NotT1BiconnectedNoDispersion
import LeanPool.TopologyByExample.Theorems.OmegaBounded
import LeanPool.TopologyByExample.Theorems.OnePointCompletelyNormal
import LeanPool.TopologyByExample.Theorems.OnePointDispersion
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenExtensionArcObstruction
import LeanPool.TopologyByExample.Theorems.OpenExtensionArcs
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
public import LeanPool.TopologyByExample.Theorems.PathlessCone
import LeanPool.TopologyByExample.Theorems.PathlessConeConnected
import LeanPool.TopologyByExample.Theorems.PathlessConeDowker
import LeanPool.TopologyByExample.Theorems.PathlessConeLocal
import LeanPool.TopologyByExample.Theorems.PathlessConeTransfers
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesAtlasV3
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators
import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators2
import LeanPool.TopologyByExample.Theorems.PolishSpacesOrderDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
import LeanPool.TopologyByExample.Theorems.PolishSpacesSmallStrata
import LeanPool.TopologyByExample.Theorems.PolishSpacesZeroDimChar
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.ProductTransfersExtra
import LeanPool.TopologyByExample.Theorems.PrueferPart01
import LeanPool.TopologyByExample.Theorems.PseudocompactCovers
import LeanPool.TopologyByExample.Theorems.RayExtensions
public import LeanPool.TopologyByExample.Theorems.Realcompact
import LeanPool.TopologyByExample.Theorems.RegularSigmaBasis
import LeanPool.TopologyByExample.Theorems.RetractMetacompactness
import LeanPool.TopologyByExample.Theorems.ScatteredObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredStudyObstructions
import LeanPool.TopologyByExample.Theorems.ScatteredZeroDimensional
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationQuotient
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
import LeanPool.TopologyByExample.Theorems.SigmaBasisProduct
import LeanPool.TopologyByExample.Theorems.SigmaCompactMetacompact
import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional
import LeanPool.TopologyByExample.Theorems.SigmaDiscreteBase
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteNormal
import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris
import LeanPool.TopologyByExample.Theorems.SlitCompletion
public import LeanPool.TopologyByExample.Theorems.SmallClasses
import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
import LeanPool.TopologyByExample.Theorems.StationaryOrdinal
import LeanPool.TopologyByExample.Theorems.StoneCechConstruction
import LeanPool.TopologyByExample.Theorems.StoneCechZeroSetConstruction
import LeanPool.TopologyByExample.Theorems.StoneFiniteCode
public import LeanPool.TopologyByExample.Theorems.Submetrizable
import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact
import LeanPool.TopologyByExample.Theorems.SuslinCarrier
import LeanPool.TopologyByExample.Theorems.T1BiconnectedTPD
import LeanPool.TopologyByExample.Theorems.TriageBatch10Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch4Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch5Theorems
import LeanPool.TopologyByExample.Theorems.TriageBatch6Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedArcProduct
import LeanPool.TopologyByExample.Theorems.UltraconnectedBiconnected
import LeanPool.TopologyByExample.Theorems.UltraconnectedDispersion
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UniformConeCategory
import LeanPool.TopologyByExample.Theorems.UniformConeCompact
import LeanPool.TopologyByExample.Theorems.UniformConeCovering
import LeanPool.TopologyByExample.Theorems.UniformConeLocalProperties
import LeanPool.TopologyByExample.Theorems.UniformConeMetacompact
import LeanPool.TopologyByExample.Theorems.UniformConeTransfers
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
/-!
Generated shared definitions, propositional schemas and deduction templates for study witnesses.

The generator was written by Codex (OpenAI's AI model) and Gemini (Google's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/
-- Generated expressions and proof tables are not manually line-wrapped.
-- Exhaustive finite tables and case proofs can exceed the hand-written declaration limit.
-- Per-command style linters for hand-written source are a large share of these modules' cost.
open Set Filter Topology Cardinal
@[expose] public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core
universe u
/-- The topological proposition at each coordinate of the ordered study. -/
def studyProperty (X : Type u) [TopologicalSpace X] (i : Fin 30) : Prop := (if i.val < 15 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then (T0Space X) else (if i.val < 2 then (T1Space X) else (T2Space X))) else (if i.val < 5 then (if i.val < 4 then (T25Space X) else (TopologyByExample.FunctionallyHausdorffSpace X)) else (if i.val < 6 then (RegularSpace X) else (CompletelyRegularSpace X)))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then (NormalSpace X) else (CompletelyNormalSpace X)) else (if i.val < 10 then (PerfectlyNormalSpace X) else (PreconnectedSpace X))) else (if i.val < 13 then (if i.val < 12 then (TopologyByExample.PathPreconnectedSpace X) else (TopologyByExample.ArcConnectedSpace X)) else (if i.val < 14 then (LocallyConnectedSpace X) else (LocallyPathConnectedSpace X))))) else (if i.val < 22 then (if i.val < 18 then (if i.val < 16 then (TopologyByExample.LocallyArcConnectedSpace X) else (if i.val < 17 then (TopologyByExample.BiconnectedSpace X) else (TopologyByExample.HasDispersionPoint X))) else (if i.val < 20 then (if i.val < 19 then (TopologyByExample.StronglyConnectedSpace X) else (TopologyByExample.TotallyPathDisconnectedSpace X)) else (if i.val < 21 then (TotallyDisconnectedSpace X) else (TotallySeparatedSpace X)))) else (if i.val < 26 then (if i.val < 24 then (if i.val < 23 then (ZeroDimensionalSpace X) else (TopologyByExample.ScatteredSpace X)) else (if i.val < 25 then (DiscreteTopology X) else (TopologicalSpace.MetrizableSpace X))) else (if i.val < 28 then (if i.val < 27 then (TopologicalSpace.IsCompletelyMetrizableSpace X) else (TopologyByExample.CountablyMetacompactSpace X)) else (if i.val < 29 then (CompactSpace X) else (ParacompactSpace X))))))
/-- The truth values of the ordered study properties on a topological space. -/
noncomputable def studyRow (X : Type u) [TopologicalSpace X] : Fin 30 → Bool := fun i ↦ @decide (studyProperty X i) (Classical.propDecidable _)
theorem dec_true {p : Prop} (h : p) : @decide p (Classical.propDecidable _) = true :=
  (@decide_eq_true_eq p (Classical.propDecidable _)).mpr h
theorem dec_false {p : Prop} (h : ¬p) : @decide p (Classical.propDecidable _) = false :=
  (@decide_eq_false_iff_not p (Classical.propDecidable _)).mpr h
theorem mk_realises {X : Type u} [TopologicalSpace X] (w : Nat) (h0 : @decide (T0Space X) (Classical.propDecidable _) = w.testBit 0) (h1 : @decide (T1Space X) (Classical.propDecidable _) = w.testBit 1) (h2 : @decide (T2Space X) (Classical.propDecidable _) = w.testBit 2) (h3 : @decide (T25Space X) (Classical.propDecidable _) = w.testBit 3) (h4 : @decide (TopologyByExample.FunctionallyHausdorffSpace X) (Classical.propDecidable _) = w.testBit 4) (h5 : @decide (RegularSpace X) (Classical.propDecidable _) = w.testBit 5) (h6 : @decide (CompletelyRegularSpace X) (Classical.propDecidable _) = w.testBit 6) (h7 : @decide (NormalSpace X) (Classical.propDecidable _) = w.testBit 7) (h8 : @decide (CompletelyNormalSpace X) (Classical.propDecidable _) = w.testBit 8) (h9 : @decide (PerfectlyNormalSpace X) (Classical.propDecidable _) = w.testBit 9) (h10 : @decide (PreconnectedSpace X) (Classical.propDecidable _) = w.testBit 10) (h11 : @decide (TopologyByExample.PathPreconnectedSpace X) (Classical.propDecidable _) = w.testBit 11) (h12 : @decide (TopologyByExample.ArcConnectedSpace X) (Classical.propDecidable _) = w.testBit 12) (h13 : @decide (LocallyConnectedSpace X) (Classical.propDecidable _) = w.testBit 13) (h14 : @decide (LocallyPathConnectedSpace X) (Classical.propDecidable _) = w.testBit 14) (h15 : @decide (TopologyByExample.LocallyArcConnectedSpace X) (Classical.propDecidable _) = w.testBit 15) (h16 : @decide (TopologyByExample.BiconnectedSpace X) (Classical.propDecidable _) = w.testBit 16) (h17 : @decide (TopologyByExample.HasDispersionPoint X) (Classical.propDecidable _) = w.testBit 17) (h18 : @decide (TopologyByExample.StronglyConnectedSpace X) (Classical.propDecidable _) = w.testBit 18) (h19 : @decide (TopologyByExample.TotallyPathDisconnectedSpace X) (Classical.propDecidable _) = w.testBit 19) (h20 : @decide (TotallyDisconnectedSpace X) (Classical.propDecidable _) = w.testBit 20) (h21 : @decide (TotallySeparatedSpace X) (Classical.propDecidable _) = w.testBit 21) (h22 : @decide (ZeroDimensionalSpace X) (Classical.propDecidable _) = w.testBit 22) (h23 : @decide (TopologyByExample.ScatteredSpace X) (Classical.propDecidable _) = w.testBit 23) (h24 : @decide (DiscreteTopology X) (Classical.propDecidable _) = w.testBit 24) (h25 : @decide (TopologicalSpace.MetrizableSpace X) (Classical.propDecidable _) = w.testBit 25) (h26 : @decide (TopologicalSpace.IsCompletelyMetrizableSpace X) (Classical.propDecidable _) = w.testBit 26) (h27 : @decide (TopologyByExample.CountablyMetacompactSpace X) (Classical.propDecidable _) = w.testBit 27) (h28 : @decide (CompactSpace X) (Classical.propDecidable _) = w.testBit 28) (h29 : @decide (ParacompactSpace X) (Classical.propDecidable _) = w.testBit 29) :
    studyRow X = (fun i : Fin 30 ↦ w.testBit i.val) := by
  funext i
  fin_cases i <;> assumption
theorem propLogic0 (P1 P2 : Prop) : (¬(P2)) → ((P1) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic1 (P1 P2 : Prop) : (¬(P1)) → ((P2) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic2 (P1 P2 P3 : Prop) : (P3) → (¬(P2)) → ((P3) → (P1) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic3 (P1 P2 : Prop) : (P2) → ((P2) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic4 (P1 P2 : Prop) : (P1) → ((P1) → (P2)) → (P2) := by
  classical
  tauto
theorem propLogic5 (P1 P2 P3 : Prop) : (P2) → (P3) → ((P2) → (P3) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic6 (P1 P2 P3 : Prop) : (P1) → (P3) → ((P1) → (P3) → (P2)) → (P2) := by
  classical
  tauto
theorem propLogic7 (P1 P2 P3 : Prop) : (P3) → (¬(P1)) → ((P3) → (P2) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic8 (P1 P2 P3 : Prop) : (P2) → (¬(P3)) → ((P1) → (P2) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic9 (P1 P2 P3 : Prop) : (P1) → (¬(P2)) → ((P1) → (P3) → (P2)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic10 (P1 P2 P3 : Prop) : (P2) → (¬(P1)) → ((P3) → (P2) → (P1)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic11 (P1 P2 P3 : Prop) : (P1) → (¬(P3)) → ((P1) → (P2) → (P3)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic12 (P1 P2 P3 : Prop) : (P2) → (¬(P3)) → ((P2) → (P1) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic13 (P1 P2 : Prop) : (¬(P1)) → (((P2) ↔ (P1))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic14 (P1 P2 : Prop) : (P1) → (((P2) ↔ (P1))) → (P2) := by
  classical
  tauto
theorem propLogic15 (P1 P2 : Prop) : (P1) → ((((P2) → (P1)) ∧ ((P1) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic16 (P1 P2 : Prop) : (¬(P2)) → ((((P1) → (P2)) ∧ ((P2) → (P1)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic17 (P1 P2 P3 : Prop) : (P2) → (¬(P1)) → ((P2) → (¬(P1)) → (P3)) → (P3) := by
  classical
  tauto
theorem propLogic18 (P1 P2 : Prop) : (P1) → ((((P1) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic19 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P2) → (P1)) ∧ ((P2) → (P3)) ∧ ((P1) → (P3) → (P2)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic20 (P1 P2 P3 : Prop) : (¬(P1)) → ((((P3) → (P2)) ∧ ((P3) → (P1)) ∧ ((P2) → (P1) → (P3)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic21 (P1 P2 P3 P4 : Prop) : (P1) → (P3) → (P2) → ((P1) → (P3) → (P2) → (P4)) → (P4) := by
  classical
  tauto
theorem propLogic22 (P1 : Prop) : ((((P1) → False))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic23 (P1 P2 : Prop) : (¬(P2)) → (((P1) ↔ (P2))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic24 (P1 P2 : Prop) : (P2) → ((((P2) → (P1) → False))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic25 (P1 : Prop) : ((((P1)))) → (P1) := by
  classical
  tauto
theorem propLogic26 (P1 P2 : Prop) : (P2) → (((P1) ↔ (P2))) → (P1) := by
  classical
  tauto
theorem propLogic27 (P1 P2 P3 : Prop) : (P2) → (¬(P1)) → ((P2) → (P3) → (P1)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic28 (P1 P2 : Prop) : (¬(P2)) → ((((P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic29 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (P4) → ((((P2) → (P3) → (P4) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic30 (P1 P2 P3 P4 : Prop) : (P3) → (P4) → ((((P2) → (P1) → (P3)) ∧ ((P2) → (P1) → (P4)) ∧ ((P3) → (P4) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic31 (P1 P2 P3 : Prop) : (¬(P1)) → (P3) → ((((P3) → (P1) ∨ (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic32 (P1 P2 : Prop) : (¬(P1)) → ((((P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic33 (P1 P2 : Prop) : (P2) → ((((P2) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic34 (P1 P2 P3 : Prop) : (P2) → (P3) → ((((P1) → (P2)) ∧ ((P1) → (P3)) ∧ ((P2) → (P3) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic35 (P1 P2 P3 P4 : Prop) : (P2) → (P4) → (¬(P1)) → ((P2) → (P3) → (P4) → (P1)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic36 (P1 P2 P3 : Prop) : (P2) → (P1) → ((P2) → (P1) → (P3)) → (P3) := by
  classical
  tauto
theorem propLogic37 (P1 P2 P3 : Prop) : (P1) → (P3) → ((((P2) → (P1)) ∧ ((P2) → (P3)) ∧ ((P1) → (P3) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic38 (P1 P2 P3 : Prop) : (P3) → (¬(P2)) → ((P1) → (P3) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic39 (P1 P2 P3 : Prop) : (P3) → (¬(P1)) → ((P2) → (P3) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic40 (P1 P2 : Prop) : (P1) → ((P1) → (¬(P2))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic41 (P1 P2 P3 : Prop) : (P1) → (P2) → ((P1) → (P2) → (P3)) → (P3) := by
  classical
  tauto
theorem propLogic42 (P1 P2 P3 : Prop) : (P3) → (P1) → ((P3) → (P1) → (P2)) → (P2) := by
  classical
  tauto
theorem propLogic43 (P1 P2 P3 : Prop) : (P3) → (P2) → ((((P3) → (P2) → (P1)) ∧ ((P3) → (P1) → (P2)))) → (P1) := by
  classical
  tauto
theorem propLogic44 (P1 P2 P3 : Prop) : (P3) → (¬(P2)) → ((((P3) → (P2) → (P1)) ∧ ((P3) → (P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic45 (P1 P2 P3 : Prop) : (P1) → (P3) → ((((P1) → (P3) → (P2)) ∧ ((P1) → (P2) → (P3)))) → (P2) := by
  classical
  tauto
theorem propLogic46 (P1 P2 P3 : Prop) : (P1) → (¬(P3)) → ((((P1) → (P3) → (P2)) ∧ ((P1) → (P2) → (P3)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic47 (P1 P2 : Prop) : (P1) → ((((P1) → (P2) → False))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic48 (P1 P2 P3 : Prop) : (P1) → (¬(P2)) → ((P3) → (P1) → (P2)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic49 (P1 P2 P3 : Prop) : (P3) → (P2) → ((P3) → (P2) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic50 (P1 P2 P3 P4 : Prop) : (P1) → (P2) → (P3) → ((P1) → (P2) → (P3) → (P4)) → (P4) := by
  classical
  tauto
theorem propLogic51 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P2)) → (¬(P4)) → ((P3) → (P1) → (¬(P2)) → (P4)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic52 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (¬(P1)) → ((P4) → (P2) → (P3) → (P1)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic53 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (¬(P2)) → ((P4) → (P3) → (P1) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic54 (P1 P2 P3 P4 : Prop) : (P1) → (P4) → (¬(P3)) → ((P1) → (P4) → (P2) → (P3)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic55 (P1 P2 P3 P4 : Prop) : (P2) → (¬(P4)) → ((((P2) → (P1) → (P3)) ∧ ((P2) → (P1) → (P4)) ∧ ((P3) → (P4) → (P1)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic56 (P1 P2 P3 : Prop) : (P2) → (¬(P3)) → ((((P2) → (P3) ∨ (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic57 (P1 P2 P3 : Prop) : (P1) → (P2) → ((((P1) → (P2) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic58 (P1 P2 P3 : Prop) : (P3) → (P1) → ((((P3) → (P1) → (P2)) ∧ ((P2) → (P3)) ∧ ((P2) → (P1)))) → (P2) := by
  classical
  tauto
theorem propLogic59 (P1 P2 P3 : Prop) : (P2) → (P1) → ((((P3) → (P2)) ∧ ((P3) → (P1)) ∧ ((P2) → (P1) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic60 (P1 P2 P3 : Prop) : (¬(P1)) → (((P3) ↔ (P2) ∧ (P1))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic61 (P1 P2 P3 : Prop) : (P3) → (P1) → ((((P3) → (P1) → (P2)) ∧ ((P3) → (P2) → (P1)))) → (P2) := by
  classical
  tauto
theorem propLogic62 (P1 P2 : Prop) : (¬(P2)) → ((((P2) → (P1)) ∧ ((P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic63 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P3) → (P1) → (P2)) ∧ ((P2) → (P3)) ∧ ((P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic64 (P1 P2 : Prop) : (P2) → ((((P2) → (P1)) ∧ ((P1) → (P2)))) → (P1) := by
  classical
  tauto
theorem propLogic65 (P1 P2 P3 : Prop) : (¬(P2)) → (P1) → ((P3) → (¬(P2)) → (¬(P1))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic66 (P1 P2 P3 : Prop) : (P1) → (¬(P3)) → ((P2) → (P1) → (P3)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic67 (P1 P2 P3 P4 P5 : Prop) : (P3) → (P5) → (P1) → (¬(P4)) → ((P3) → (P5) → (P2) → (P1) → (P4)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic68 (P1 P2 P3 : Prop) : (¬(P3)) → (((P1) ↔ (P3) ∧ (P2))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic69 (P1 P2 P3 P4 P5 P6 : Prop) : (P4) → (P5) → (P2) → (P3) → (¬(P6)) → ((((P4) → (P5) → (P2) → (P3) → (P1) → (P6)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic70 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (P2) → (P3) → ((((P4) → (P5) → (P2) → (P3) → (P1)) ∧ ((P4) → (P5) → (P1) → (P2)) ∧ ((P4) → (P5) → (P1) → (P3)))) → (P1) := by
  classical
  tauto
theorem propLogic71 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P3)) → ((((P4) → (P5) → (P2) → (P3) → (P1)) ∧ ((P4) → (P5) → (P1) → (P2)) ∧ ((P4) → (P5) → (P1) → (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic72 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (P4) → (P5) → ((((P1) → (P2) → (P4) → (P5) → (P3)) ∧ ((P1) → (P2) → (P3) → (P4)) ∧ ((P1) → (P2) → (P3) → (P5)))) → (P3) := by
  classical
  tauto
theorem propLogic73 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P4)) → ((((P1) → (P2) → (P4) → (P5) → (P3)) ∧ ((P1) → (P2) → (P3) → (P4)) ∧ ((P1) → (P2) → (P3) → (P5)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic74 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P5)) → ((((P1) → (P2) → (P4) → (P5) → (P3)) ∧ ((P1) → (P2) → (P3) → (P4)) ∧ ((P1) → (P2) → (P3) → (P5)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic75 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (¬(P1)) → ((P4) → (P3) → (P2) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic76 (P1 P2 P3 : Prop) : (¬(P2)) → (((P3) ↔ (P2) ∧ (P1))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic77 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P1) → ((((P4) → (P1) → (P5)) ∧ ((P2) → (P3) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic78 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Prop) : (P2) → (P11) → (¬(P9)) → (¬(P12)) → ((((P2) → (P11) → (P7) → (P9) ∨ (P12)) ∧ ((P1) → (P10) → (P7) → (P13) ∨ (P8)) ∧ ((P4) → (P13) → (P5) → (P7)) ∧ ((P6) → (P3) → (P12) → (P7)))) → (¬(P7)) := by
  classical
  tauto
theorem propLogic79 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : (P6) → (P4) → (P1) → (P8) → (P10) → ((((P6) → (P4) → (P1) → (P8) → (P10) → (P7)) ∧ ((P2) → (P9) → (P11) → (P5) → (P3) → (P7)))) → (P7) := by
  classical
  tauto
theorem propLogic80 (P1 P2 P3 : Prop) : (P2) → (P1) → ((((P2) → (P1) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic81 (P1 P2 P3 : Prop) : (P1) → (P2) → ((((P1) → (P2) → (P3)) ∧ ((P1) → (P3) → (P2)))) → (P3) := by
  classical
  tauto
theorem propLogic82 (P1 P2 P3 P4 : Prop) : (P3) → (P2) → (¬(P1)) → ((P4) → (P3) → (P2) → (P1)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic83 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (¬(P1)) → ((P2) → (P3) → (P4) → (P1)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic84 (P1 P2 P3 : Prop) : (P1) → (¬(P2)) → ((((P1) → (P2) → (P3)) ∧ ((P1) → (P3) → (P2)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic85 (P1 P2 P3 P4 : Prop) : (P4) → (P2) → (¬(P3)) → ((P1) → (P4) → (P2) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic86 (P1 P2 P3 P4 : Prop) : (P2) → (P4) → (¬(P3)) → ((P2) → (P4) → (P1) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic87 (P1 P2 P3 : Prop) : (¬(P1)) → (¬(P3)) → ((P2) → (¬(P1)) → (P3)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic88 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P2) → (¬(P1)) → ((P5) → (P4) → (P2) → (P3) → (P1)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic89 (P1 P2 P3 : Prop) : (P2) → (¬(P3)) → ((P2) → (¬(P1)) → (P3)) → (P1) := by
  classical
  tauto
theorem propLogic90 (P1 P2 P3 : Prop) : (P2) → (P1) → ((((P2) → (P1) → (P3)) ∧ ((P3) → (P2)) ∧ ((P3) → (P1)))) → (P3) := by
  classical
  tauto
theorem propLogic91 (P1 P2 P3 : Prop) : (P1) → (¬(P3)) → ((((P1) → (P3) ∨ (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic92 (P1 P2 P3 P4 : Prop) : (P1) → (P2) → (¬(P4)) → ((P1) → (P2) → (P3) → (P4)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic93 (P1 P2 P3 : Prop) : (¬(P2)) → (((P1) ↔ (P3) ∧ (P2))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic94 (P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop) : (¬(P6)) → (P9) → (P5) → (¬(P3)) → ((((P8) → (P4) → (P1) → (P7) ∨ (P2)) ∧ ((P9) → (P5) → (P1) → (P6) ∨ (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic95 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P4) → ((((P5) → (P1) → (P3)) ∧ ((P2) → (P4) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic96 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : (P2) → (P9) → (P11) → (P6) → (P3) → ((((P7) → (P4) → (P1) → (P8) → (P10) → (P5)) ∧ ((P2) → (P9) → (P11) → (P6) → (P3) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic97 (P1 P2 P3 : Prop) : (¬(P3)) → (((P1) ↔ (P2) ∧ (P3))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic98 (P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop) : (¬(P6)) → (P9) → (P5) → (¬(P3)) → ((((P9) → (P5) → (P1) → (P6) ∨ (P3)) ∧ ((P8) → (P4) → (P1) → (P7) ∨ (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic99 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P5) → ((((P4) → (P2) → (P3)) ∧ ((P1) → (P5) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic100 (P1 P2 P3 : Prop) : (¬(P2)) → (((P1) ↔ (P2) ∧ (P3))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic101 (P1 P2 P3 : Prop) : (P1) → (P3) → ((((P1) → (P3) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic102 (P1 P2 P3 : Prop) : (P3) → (P1) → ((P3) → (P1) → (¬(P2))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic103 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P3) → (¬(P1)) → ((P5) → (P4) → (P2) → (P3) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic104 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P2) → (P3) → ((P5) → (P4) → (P2) → (P3) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic105 (P1 P2 : Prop) : (P1) → ((((P1) → (P2)) ∧ ((P2) → (P1)))) → (P2) := by
  classical
  tauto
theorem propLogic106 (P1 P2 P3 P4 : Prop) : (P1) → (P2) → (¬(P3)) → ((P1) → (P4) → (P2) → (P3)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic107 (P1 P2 : Prop) : (¬(P1)) → ((((P1) → (P2)) ∧ ((P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic108 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (P4) → ((P2) → (P3) → (P4) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic109 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P3) → (P2) → ((((P5) → (P4) → (P3) → (P2) → (P1)) ∧ ((P5) → (P4) → (P1) → (P3)) ∧ ((P5) → (P4) → (P1) → (P2)))) → (P1) := by
  classical
  tauto
theorem propLogic110 (P1 P2 P3 P4 P5 P6 : Prop) : (P5) → (P4) → (P3) → (P2) → (¬(P6)) → ((((P5) → (P4) → (P3) → (P2) → (P1) → (P6)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic111 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P3)) → ((((P5) → (P4) → (P3) → (P2) → (P1)) ∧ ((P5) → (P4) → (P1) → (P3)) ∧ ((P5) → (P4) → (P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic112 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P4)) → ((((P2) → (P1) → (P5) → (P4) → (P3)) ∧ ((P2) → (P1) → (P3) → (P5)) ∧ ((P2) → (P1) → (P3) → (P4)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic113 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (P5) → (P4) → ((((P2) → (P1) → (P5) → (P4) → (P3)) ∧ ((P2) → (P1) → (P3) → (P5)) ∧ ((P2) → (P1) → (P3) → (P4)))) → (P3) := by
  classical
  tauto
theorem propLogic114 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P2)) → ((((P4) → (P5) → (P2) → (P3) → (P1)) ∧ ((P4) → (P5) → (P1) → (P2)) ∧ ((P4) → (P5) → (P1) → (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic115 (P1 P2 P3 P4 : Prop) : (P1) → (P3) → (¬(P2)) → ((P1) → (P3) → (P4) → (P2)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic116 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P3) → (P2) → (P4) → ((P1) → (P3) → (P2) → (P4) → (P5)) → (P5) := by
  classical
  tauto
theorem propLogic117 (P1 P2 P3 P4 : Prop) : (P1) → (P4) → (P2) → ((P1) → (P4) → (P2) → (P3)) → (P3) := by
  classical
  tauto
theorem propLogic118 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P3) → (P2) → (¬(P4)) → ((P5) → (P3) → (P1) → (P2) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic119 (P1 P2 P3 P4 P5 P6 : Prop) : (P1) → (P4) → (P5) → (¬(P3)) → (¬(P2)) → ((P1) → (P6) → (P4) → (P5) → (¬(P3)) → (P2)) → (¬(P6)) := by
  classical
  tauto
theorem propLogic120 (P1 P2 P3 : Prop) : (P3) → (¬(P1)) → ((((P3) → (P1) → (P2)) ∧ ((P3) → (P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic121 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (P1) → (P3) → ((((P4) → (P5) → (P1) → (P3) → (P2)) ∧ ((P4) → (P5) → (P2) → (P1)) ∧ ((P4) → (P5) → (P2) → (P3)))) → (P2) := by
  classical
  tauto
theorem propLogic122 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P3)) → ((((P4) → (P5) → (P1) → (P3) → (P2)) ∧ ((P4) → (P5) → (P2) → (P1)) ∧ ((P4) → (P5) → (P2) → (P3)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic123 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (P3) → (P5) → ((((P1) → (P2) → (P3) → (P5) → (P4)) ∧ ((P1) → (P2) → (P4) → (P3)) ∧ ((P1) → (P2) → (P4) → (P5)))) → (P4) := by
  classical
  tauto
theorem propLogic124 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P3)) → ((((P1) → (P2) → (P3) → (P5) → (P4)) ∧ ((P1) → (P2) → (P4) → (P3)) ∧ ((P1) → (P2) → (P4) → (P5)))) → (¬(P4)) := by
  classical
  tauto
theorem propLogic125 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P5)) → ((((P1) → (P2) → (P3) → (P5) → (P4)) ∧ ((P1) → (P2) → (P4) → (P3)) ∧ ((P1) → (P2) → (P4) → (P5)))) → (¬(P4)) := by
  classical
  tauto
theorem propLogic126 (P1 P2 P3 : Prop) : (P3) → (P1) → ((((P3) → (P1) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic127 (P1 P2 P3 : Prop) : (¬(P1)) → ((((P2) → (P1)) ∧ ((P2) → (P3)) ∧ ((P1) → (P3) → (P2)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic128 (P1 P2 P3 P4 : Prop) : (P2) → (¬(P3)) → ((((P2) → (P1) → (P3)) ∧ ((P2) → (P1) → (P4)) ∧ ((P3) → (P4) → (P1)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic129 (P1 P2 P3 : Prop) : (¬(P2)) → ((((P2) → (P1) → (P3)) ∧ ((P3) → (P2)) ∧ ((P3) → (P1)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic130 (P1 P2 P3 P4 : Prop) : (P4) → (P2) → (¬(P3)) → ((((P4) → (P2) → (P3) ∨ (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic131 (P1 P2 P3 P4 : Prop) : (P1) → (P4) → (P2) → ((((P1) → (P4) → (P2) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic132 (P1 P2 : Prop) : (¬(P2)) → (¬(P2)) → ((((P1) → (P2) ∨ (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic133 (P1 P2 : Prop) : (P2) → (P2) → ((P2) → (P2) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic134 (P1 P2 P3 P4 P5 : Prop) : (¬(P4)) → (P5) → (P3) → (¬(P2)) → ((((P5) → (P3) → (P1) → (P4) ∨ (P2)) ∧ ((P5) → (P3) → (P1) → (P4) ∨ (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic135 (P1 P2 P3 : Prop) : (P1) → (P3) → ((((P3) → (P1) → (P2)) ∧ ((P1) → (P3) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic136 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P1) → (P6) → (¬(P5)) → (¬(P7)) → ((((P1) → (P6) → (P3) → (P5) ∨ (P7)) ∧ ((P1) → (P6) → (P3) → (P7) ∨ (P5)) ∧ ((P2) → (P7) → (P4) → (P3)) ∧ ((P4) → (P2) → (P7) → (P3)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic137 (P1 P2 P3 : Prop) : (P3) → (P2) → (((P1) ↔ (P3) ∧ (P2))) → (P1) := by
  classical
  tauto
theorem propLogic138 (P1 P2 P3 : Prop) : (P2) → (P3) → (((P1) ↔ (P2) ∧ (P3))) → (P1) := by
  classical
  tauto
theorem propLogic139 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (P2) → ((P4) → (P3) → (P2) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic140 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (¬(P2)) → ((P1) → (P4) → (P3) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic141 (P1 P2 P3 P4 : Prop) : (P3) → (¬(P2)) → (¬(P4)) → ((P3) → (P1) → (¬(P2)) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic142 (P1 P2 P3 P4 : Prop) : (P3) → (P2) → (¬(P1)) → ((P3) → (P4) → (P2) → (P1)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic143 (P1 P2 P3 P4 : Prop) : (P4) → (P1) → (¬(P2)) → ((P4) → (P3) → (P1) → (P2)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic144 (P1 P2 P3 P4 P5 : Prop) : (P3) → (P2) → (P4) → (¬(P5)) → ((P1) → (P3) → (P2) → (P4) → (P5)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic145 (P1 P2 P3 P4 : Prop) : (P3) → (P2) → (¬(P4)) → ((P1) → (P3) → (P2) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic146 (P1 P2 P3 : Prop) : (¬(P1)) → (((P2) ↔ (P1) ∧ (P3))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic147 (P1 P2 P3 : Prop) : (¬(P3)) → (((P2) ↔ (P1) ∧ (P3))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic148 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P1) → (P2)) ∧ ((P1) → (P3)) ∧ ((P2) → (P3) → (P1)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic149 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P5)) → ((((P2) → (P1) → (P5) → (P4) → (P3)) ∧ ((P2) → (P1) → (P3) → (P5)) ∧ ((P2) → (P1) → (P3) → (P4)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic150 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P1)) → ((((P4) → (P5) → (P1) → (P3) → (P2)) ∧ ((P4) → (P5) → (P2) → (P1)) ∧ ((P4) → (P5) → (P2) → (P3)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic151 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (P3) → (P4) → ((((P1) → (P2) → (P3) → (P4) → (P5)) ∧ ((P1) → (P2) → (P5) → (P3)) ∧ ((P1) → (P2) → (P5) → (P4)))) → (P5) := by
  classical
  tauto
theorem propLogic152 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (P1) → (P2) → ((((P4) → (P5) → (P1) → (P2) → (P3)) ∧ ((P4) → (P5) → (P3) → (P1)) ∧ ((P4) → (P5) → (P3) → (P2)))) → (P3) := by
  classical
  tauto
theorem propLogic153 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P3)) → ((((P1) → (P2) → (P3) → (P4) → (P5)) ∧ ((P1) → (P2) → (P5) → (P3)) ∧ ((P1) → (P2) → (P5) → (P4)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic154 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P2) → (¬(P4)) → ((((P1) → (P2) → (P3) → (P4) → (P5)) ∧ ((P1) → (P2) → (P5) → (P3)) ∧ ((P1) → (P2) → (P5) → (P4)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic155 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P2)) → ((((P4) → (P5) → (P1) → (P2) → (P3)) ∧ ((P4) → (P5) → (P3) → (P1)) ∧ ((P4) → (P5) → (P3) → (P2)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic156 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P5) → (¬(P1)) → ((((P4) → (P5) → (P1) → (P2) → (P3)) ∧ ((P4) → (P5) → (P3) → (P1)) ∧ ((P4) → (P5) → (P3) → (P2)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic157 (P1 P2 P3 : Prop) : (¬(P1)) → (((P2) ↔ (P3) ∧ (P1))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic158 (P1 P2 P3 : Prop) : (P3) → (P1) → (((P2) ↔ (P3) ∧ (P1))) → (P2) := by
  classical
  tauto
theorem propLogic159 (P1 P2 P3 : Prop) : (¬(P3)) → (((P2) ↔ (P3) ∧ (P1))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic160 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (P4) → (P3) → ((((P2) → (P1) → (P4) → (P3) → (P5)) ∧ ((P2) → (P1) → (P5) → (P4)) ∧ ((P2) → (P1) → (P5) → (P3)))) → (P5) := by
  classical
  tauto
theorem propLogic161 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P2) → (P1) → ((((P5) → (P4) → (P2) → (P1) → (P3)) ∧ ((P5) → (P4) → (P3) → (P2)) ∧ ((P5) → (P4) → (P3) → (P1)))) → (P3) := by
  classical
  tauto
theorem propLogic162 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P4)) → ((((P2) → (P1) → (P4) → (P3) → (P5)) ∧ ((P2) → (P1) → (P5) → (P4)) ∧ ((P2) → (P1) → (P5) → (P3)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic163 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P3)) → ((((P2) → (P1) → (P4) → (P3) → (P5)) ∧ ((P2) → (P1) → (P5) → (P4)) ∧ ((P2) → (P1) → (P5) → (P3)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic164 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P2)) → ((((P5) → (P4) → (P2) → (P1) → (P3)) ∧ ((P5) → (P4) → (P3) → (P2)) ∧ ((P5) → (P4) → (P3) → (P1)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic165 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P1)) → ((((P5) → (P4) → (P2) → (P1) → (P3)) ∧ ((P5) → (P4) → (P3) → (P2)) ∧ ((P5) → (P4) → (P3) → (P1)))) → (¬(P3)) := by
  classical
  tauto
theorem propLogic166 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : (P6) → (P3) → (P2) → (P9) → (P11) → ((((P6) → (P3) → (P2) → (P9) → (P11) → (P5)) ∧ ((P1) → (P8) → (P10) → (P7) → (P4) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic167 (P1 P2 P3 : Prop) : (¬(P2)) → (¬(P3)) → ((((P1) → (P2) ∨ (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic168 (P1 P2 P3 P4 : Prop) : (P4) → (P2) → (¬(P1)) → ((P3) → (P4) → (P2) → (P1)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic169 (P1 P2 P3 : Prop) : (¬(P2)) → ((((P1) → (P2)) ∧ ((P1) → (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic170 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P1) → (P2)) ∧ ((P1) → (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic171 (P1 P2 P3 P4 : Prop) : (P1) → (P3) → (¬(P2)) → ((P1) → (P4) → (P3) → (P2)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic172 (P1 P2 P3 P4 P5 : Prop) : (P4) → (P2) → ((((P4) → (P2) → (P3)) ∧ ((P1) → (P5) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic173 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P2)) → ((((P5) → (P4) → (P3) → (P2) → (P1)) ∧ ((P5) → (P4) → (P1) → (P3)) ∧ ((P5) → (P4) → (P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic174 (P1 P2 P3 P4 : Prop) : (P3) → (P4) → (¬(P1)) → ((P3) → (P4) → (P2) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic175 (P1 P2 P3 P4 : Prop) : (¬(P4)) → (¬(P3)) → (¬(P2)) → ((¬(P4)) → (P1) → (¬(P3)) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic176 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P1) → (P3)) ∧ ((P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic177 (P1 P2 P3 P4 : Prop) : (P2) → (P4) → (P3) → ((P2) → (P4) → (P3) → (P1)) → (P1) := by
  classical
  tauto
theorem propLogic178 (P1 P2 : Prop) : (P2) → (P2) → (((P1) ↔ (P2) ∧ (P2))) → (P1) := by
  classical
  tauto
theorem propLogic179 (P1 P2 : Prop) : (¬(P2)) → (((P1) ↔ (P2) ∧ (P2))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic180 (P1 P2 P3 P4 : Prop) : (P2) → (P4) → (¬(P3)) → ((P2) → (P1) → (P4) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic181 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (¬(P4)) → ((P2) → (P3) → (P1) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic182 (P1 P2 P3 : Prop) : (P3) → (¬(P1)) → ((((P3) → (P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic183 (P1 P2 P3 P4 : Prop) : (¬(P2)) → (P4) → (¬(P3)) → ((P1) → (¬(P2)) → (P4) → (P3)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic184 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (P5) → (P3) → ((((P2) → (P1) → (P5) → (P3) → (P4)) ∧ ((P2) → (P1) → (P4) → (P5)) ∧ ((P2) → (P1) → (P4) → (P3)))) → (P4) := by
  classical
  tauto
theorem propLogic185 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (P3) → (P1) → ((((P5) → (P4) → (P3) → (P1) → (P2)) ∧ ((P5) → (P4) → (P2) → (P3)) ∧ ((P5) → (P4) → (P2) → (P1)))) → (P2) := by
  classical
  tauto
theorem propLogic186 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P5)) → ((((P2) → (P1) → (P5) → (P3) → (P4)) ∧ ((P2) → (P1) → (P4) → (P5)) ∧ ((P2) → (P1) → (P4) → (P3)))) → (¬(P4)) := by
  classical
  tauto
theorem propLogic187 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P3)) → ((((P5) → (P4) → (P3) → (P1) → (P2)) ∧ ((P5) → (P4) → (P2) → (P3)) ∧ ((P5) → (P4) → (P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic188 (P1 P2 P3 P4 : Prop) : (P4) → (P1) → (¬(P3)) → ((P2) → (P4) → (P1) → (P3)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic189 (P1 P2 P3 : Prop) : (P1) → (¬(P2)) → ((P1) → (¬(P3)) → (P2)) → (P3) := by
  classical
  tauto
theorem propLogic190 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P3)) → (¬(P2)) → ((P4) → (P1) → (¬(P3)) → (P2)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic191 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (¬(P3)) → ((((P2) → (P1) → (P5) → (P3) → (P4)) ∧ ((P2) → (P1) → (P4) → (P5)) ∧ ((P2) → (P1) → (P4) → (P3)))) → (¬(P4)) := by
  classical
  tauto
theorem propLogic192 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P4) → (¬(P1)) → ((((P5) → (P4) → (P3) → (P1) → (P2)) ∧ ((P5) → (P4) → (P2) → (P3)) ∧ ((P5) → (P4) → (P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic193 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : (P2) → (P9) → (P11) → (P5) → (P3) → ((((P7) → (P4) → (P1) → (P8) → (P10) → (P6)) ∧ ((P2) → (P9) → (P11) → (P5) → (P3) → (P6)))) → (P6) := by
  classical
  tauto
theorem propLogic194 (P1 P2 P3 : Prop) : (¬(P3)) → (¬(P2)) → ((((P1) → (P3) ∨ (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic195 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P3) → ((((P5) → (P1) → (P4)) ∧ ((P2) → (P3) → (P4)))) → (P4) := by
  classical
  tauto
theorem propLogic196 (P1 P2 P3 : Prop) : (¬(P3)) → (¬(P2)) → ((P1) → (¬(P3)) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic197 (P1 P2 P3 P4 : Prop) : (P3) → (P4) → (¬(P2)) → ((P1) → (P3) → (P4) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic198 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P1) → (P2) → (P6) → (P7) → (P3) → (P5) → ((((P1) → (P2) → (P6) → (P7) → (P3) → (P5) → (P4)))) → (P4) := by
  classical
  tauto
theorem propLogic199 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P1) → (P2) → (P7) → (P6) → (P3) → (P4) → ((((P1) → (P2) → (P7) → (P6) → (P3) → (P4) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic200 (P1 P2 P3 P4 : Prop) : (P2) → (P1) → (¬(P4)) → ((P2) → (P3) → (P1) → (P4)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic201 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P1) → (P2) → (P7) → (P6) → (P3) → (P5) → ((((P1) → (P2) → (P7) → (P6) → (P3) → (P5) → (P4)))) → (P4) := by
  classical
  tauto
theorem propLogic202 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P3)) → (¬(P2)) → ((¬(P4)) → (P1) → (¬(P3)) → (P2)) → (P4) := by
  classical
  tauto
theorem propLogic203 (P1 P2 P3 : Prop) : (P1) → (P1) → (P3) → (P3) → ((((P1) → (P1) → (P3) → (P3) → (P2)) ∧ ((P1) → (P1) → (P2) → (P3)) ∧ ((P1) → (P1) → (P2) → (P3)))) → (P2) := by
  classical
  tauto
theorem propLogic204 (P1 P2 P3 P4 : Prop) : (P2) → (P1) → (¬(P3)) → ((P2) → (P4) → (P1) → (P3)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic205 (P1 P2 P3 : Prop) : (P1) → (P1) → (¬(P3)) → ((((P1) → (P1) → (P3) → (P3) → (P2)) ∧ ((P1) → (P1) → (P2) → (P3)) ∧ ((P1) → (P1) → (P2) → (P3)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic206 (P1 P2 P3 : Prop) : (P3) → (P3) → (¬(P2)) → ((((P3) → (P3) → (P2) → (P2) → (P1)) ∧ ((P3) → (P3) → (P1) → (P2)) ∧ ((P3) → (P3) → (P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic207 (P1 P2 P3 : Prop) : (P3) → (P3) → (P2) → (P2) → ((((P3) → (P3) → (P2) → (P2) → (P1)) ∧ ((P3) → (P3) → (P1) → (P2)) ∧ ((P3) → (P3) → (P1) → (P2)))) → (P1) := by
  classical
  tauto
theorem propLogic208 (P1 P2 P3 P4 : Prop) : (P3) → (P3) → (P2) → (P2) → (¬(P4)) → ((((P3) → (P3) → (P2) → (P2) → (P1) → (P4)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic209 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P2)) → (¬(P3)) → ((P1) → (¬(P2)) → (P4) → (P3)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic210 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P1) → (P2) → (P6) → (P7) → (P4) → (P5) → ((((P1) → (P2) → (P6) → (P7) → (P4) → (P5) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic211 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P2) → (P1) → (P7) → (P6) → (P5) → (P4) → ((((P2) → (P1) → (P7) → (P6) → (P5) → (P4) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic212 (P1 P2 P3 P4 : Prop) : (P1) → (P3) → (¬(P4)) → ((P1) → (P2) → (P3) → (P4)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic213 (P1 P2 P3 P4 : Prop) : (P1) → (P3) → (¬(P4)) → ((P1) → (P3) → (P2) → (P4)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic214 (P1 P2 P3 : Prop) : (P2) → ((((P2) → (P1)) ∧ ((P3) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic215 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P1) → ((((P5) → (P1) → (P3)) ∧ ((P2) → (P4) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic216 (P1 P2 P3 : Prop) : (¬(P1)) → ((((P3) → (P1) → (P2)) ∧ ((P2) → (P3)) ∧ ((P2) → (P1)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic217 (P1 P2 P3 P4 P5 P6 P7 P8 : Prop) : (P4) → (P1) → ((((P8) → False) ∧ ((P7) → (P6)) ∧ ((P3) → (P2)) ∧ ((P4) → (P1) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic218 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Prop) : (P1) → (P10) → (¬(P8)) → (¬(P13)) → ((((P1) → (P10) → (P5) → (P8) ∨ (P13)) ∧ ((P2) → (P11) → (P5) → (P12) ∨ (P9)) ∧ ((P3) → (P12) → (P7) → (P5)) ∧ ((P6) → (P4) → (P13) → (P5)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic219 (P1 P2 : Prop) : (P1) → ((P2) → (¬(P1))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic220 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P5) → (¬(P4)) → (¬(P2)) → ((P3) → (P1) → (P5) → (¬(P4)) → (P2)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic221 (P1 P2 P3 : Prop) : (P3) → (P1) → ((P3) → (¬(P2)) → (¬(P1))) → (P2) := by
  classical
  tauto
theorem propLogic222 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (P3) → (P5) → ((P2) → (P1) → (P3) → (P5) → (P4)) → (P4) := by
  classical
  tauto
theorem propLogic223 (P1 P2 P3 : Prop) : (P3) → (¬(P2)) → ((((P3) → (P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic224 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P3) → (P4) → (¬(P5)) → ((P1) → (P3) → (P2) → (P4) → (P5)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic225 (P1 P2 : Prop) : (¬(P1)) → ((((P2) → (P1)) ∧ ((P1) → (P2)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic226 (P1 P2 P3 : Prop) : (P3) → (¬(P1)) → ((P3) → (¬(P1)) → (P2)) → (P2) := by
  classical
  tauto
theorem propLogic227 (P1 P2 P3 P4 : Prop) : (P1) → (P4) → (P3) → ((P2) → (P1) → (P4) → (¬(P3))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic228 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 : Prop) : (P7) → (P4) → (P1) → (P8) → (P10) → ((((P7) → (P4) → (P1) → (P8) → (P10) → (P5)) ∧ ((P2) → (P9) → (P11) → (P6) → (P3) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic229 (P1 P2 P3 P4 P5 P6 P7 P8 : Prop) : (P2) → (P8) → (P5) → (P1) → (P7) → (P4) → (P6) → ((((P2) → (P8) → (P5) → (P1) → (P7) → (P4) → (P6) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic230 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (¬(P1)) → ((P2) → (P3) → (¬(P4)) → (P1)) → (P4) := by
  classical
  tauto
theorem propLogic231 (P1 P2 : Prop) : (P2) → ((((P1) → (P2)) ∧ ((P2) → (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic232 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (¬(P2)) → ((((P4) → (P3) → (P2) ∨ (P1)))) → (P1) := by
  classical
  tauto
theorem propLogic233 (P1 P2 P3 P4 : Prop) : (P4) → (P2) → (¬(P1)) → ((((P4) → (P2) → (P1) ∨ (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic234 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 : Prop) : (P2) → (P11) → (¬(P9)) → (¬(P12)) → ((((P2) → (P11) → (P5) → (P9) ∨ (P12)) ∧ ((P1) → (P10) → (P5) → (P13) ∨ (P8)) ∧ ((P4) → (P13) → (P6) → (P5)) ∧ ((P7) → (P3) → (P12) → (P5)))) → (¬(P5)) := by
  classical
  tauto
theorem propLogic235 (P1 P2 P3 P4 P5 P6 : Prop) : (P1) → (P5) → (P6) → (P4) → (P2) → ((((P4) → (P2) → (P1) → (P5) → (P6) → (P3)) ∧ ((P1) → (P5) → (P6) → (P4) → (P2) → (P3)))) → (P3) := by
  classical
  tauto
theorem propLogic236 (P1 P2 P3 P4 : Prop) : (P3) → (P1) → (¬(P2)) → ((P4) → (P3) → (P1) → (P2)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic237 (P1 P2 P3 P4 P5 : Prop) : (P3) → (P1) → (P4) → (¬(P5)) → ((P2) → (P3) → (P1) → (P4) → (P5)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic238 (P1 P2 P3 P4 : Prop) : (P2) → (P3) → (¬(P4)) → ((P1) → (P2) → (P3) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic239 (P1 P2 P3 : Prop) : (¬(P3)) → ((((P2) → (P3)) ∧ ((P1) → (P3)))) → (¬(P2)) := by
  classical
  tauto
theorem propLogic240 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P2) → (P1) → (P6) → (P7) → (P5) → (P3) → ((((P2) → (P1) → (P6) → (P7) → (P5) → (P3) → (P4)))) → (P4) := by
  classical
  tauto
theorem propLogic241 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P3) → (P1) → (¬(P5)) → ((P2) → (P3) → (P1) → (P4) → (P5)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic242 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P5) → (P3) → (¬(P2)) → ((P1) → (P5) → (P4) → (P3) → (P2)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic243 (P1 P2 P3 P4 P5 P6 P7 P8 P9 : Prop) : (¬(P7)) → (P8) → (P4) → (¬(P2)) → ((((P8) → (P4) → (P1) → (P7) ∨ (P2)) ∧ ((P9) → (P5) → (P1) → (P6) ∨ (P3)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic244 (P1 P2 P3 : Prop) : (P3) → (P1) → ((((P2) → (P3)) ∧ ((P2) → (P1)) ∧ ((P3) → (P1) → (P2)))) → (P2) := by
  classical
  tauto
theorem propLogic245 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P4) → (P3) → (¬(P2)) → ((P1) → (P5) → (P4) → (P3) → (P2)) → (¬(P5)) := by
  classical
  tauto
theorem propLogic246 (P1 P2 P3 P4 P5 : Prop) : (P5) → (P1) → (P2) → (¬(P4)) → ((P3) → (P5) → (P1) → (P2) → (P4)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic247 (P1 P2 P3 P4 : Prop) : (P4) → (¬(P3)) → (¬(P2)) → ((P4) → (P1) → (¬(P3)) → (P2)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic248 (P1 P2 P3 P4 : Prop) : ((((P2) → False) ∧ ((P3) → False) ∧ ((P1) → False) ∧ ((P4) → False))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic249 (P1 P2 P3 P4 : Prop) : (P1) → (P2) → (¬(P3)) → ((P1) → (P2) → (P4) → (P3)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic250 (P1 P2 P3 P4 P5 P6 P7 : Prop) : (P2) → (P1) → (P7) → (P6) → (P4) → (P3) → ((((P2) → (P1) → (P7) → (P6) → (P4) → (P3) → (P5)))) → (P5) := by
  classical
  tauto
theorem propLogic251 (P1 P2 P3 : Prop) : (P1) → (P3) → ((P1) → (¬(P2)) → (¬(P3))) → (P2) := by
  classical
  tauto
theorem propLogic252 (P1 P2 P3 P4 P5 : Prop) : (P1) → (P3) → (P2) → (¬(P5)) → ((P1) → (P3) → (P2) → (P4) → (P5)) → (¬(P4)) := by
  classical
  tauto
theorem propLogic253 (P1 P2 P3 P4 P5 : Prop) : (P3) → (P5) → (P2) → (¬(P4)) → ((P3) → (P5) → (P2) → (P1) → (P4)) → (¬(P1)) := by
  classical
  tauto
theorem propLogic254 (P1 P2 P3 : Prop) : (¬(P2)) → ((((P1) → (P3)) ∧ ((P1) → (P2)))) → (¬(P1)) := by
  classical
  tauto
theorem propLogic255 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P2)) → (P4) → ((P1) → (¬(P2)) → (P4) → (P3)) → (P3) := by
  classical
  tauto
theorem propLogic256 (P1 P2 P3 P4 P5 : Prop) : (P2) → (P1) → (P4) → (¬(P5)) → ((P2) → (P3) → (P1) → (P4) → (P5)) → (¬(P3)) := by
  classical
  tauto
theorem propLogic257 (P1 P2 P3 P4 : Prop) : (P4) → (P3) → (¬(P1)) → ((P2) → (P4) → (P3) → (P1)) → (¬(P2)) := by
  classical
  tauto
theorem propLogic258 (P1 P2 P3 P4 : Prop) : (P1) → (¬(P3)) → (¬(P2)) → ((P1) → (¬(P3)) → (P4) → (P2)) → (¬(P4)) := by
  classical
  tauto

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.admits-topological-group-structure-implies-bihomogeneous» (X : Type _) [TopologicalSpace X] [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    TopologyByExample.BihomogeneousSpace X :=
  TopologyByExample.PolishSpaces.admitsTopologicalGroupStructure_bihomogeneous

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.alexandrov-implies-first-countable» (X : Type _) [TopologicalSpace X] [AlexandrovDiscrete X] :
    FirstCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.alexandrov-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [AlexandrovDiscrete X] :
    LocallyPathConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.alexandrov-t1-implies-discrete» (X : Type _) [TopologicalSpace X] [AlexandrovDiscrete X] [T1Space X] :
    DiscreteTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.almost-discrete-implies-completely-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    CompletelyNormalSpace X :=
  TopologyByExample.AlmostDiscreteSpace.completelyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.almost-discrete-implies-not-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    ¬(DiscreteTopology X) :=
  TopologyByExample.AlmostDiscreteSpace.not_discreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.almost-discrete-implies-scattered» (X : Type _) [TopologicalSpace X] [TopologyByExample.AlmostDiscreteSpace X] :
    TopologyByExample.ScatteredSpace X :=
  TopologyByExample.AlmostDiscreteSpace.scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.anticompact-t1-implies-sequentially-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X] [T1Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
  TopologyByExample.AnticompactSpace.sequentiallyDiscreteSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.anticompact-t1-weakly-locally-compact-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.AnticompactSpace X] [T1Space X] [WeaklyLocallyCompactSpace X] :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_anticompactSpace_of_t1Space_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.arc-connected-implies-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.arc-connected-scattered-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_arcConnectedSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.baire-nonempty-implies-second-category» (X : Type _) [TopologicalSpace X] [BaireSpace X] [Nonempty X] :
    ¬ IsMeagre (Set.univ : Set X) :=
  TopologyByExample.not_isMeagre_univ_of_baireSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-arc-connected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [TopologyByExample.ArcConnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.BiconnectedSpace.subsingleton_of_arcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-implies-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] :
    PreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-locally-arc-connected-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    DiscreteTopology X :=
  TopologyByExample.BiconnectedSpace.discreteTopology_of_locallyArcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-locally-connected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [LocallyConnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_locallyConnectedSpace_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-not-dispersion-scattered-implies-finite» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] (h2 : ¬(TopologyByExample.HasDispersionPoint X)) [TopologyByExample.ScatteredSpace X] :
    Finite X :=
  TopologyByExample.finite_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-not-dispersion-scattered-implies-locally-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] (h2 : ¬(TopologyByExample.HasDispersionPoint X)) [TopologyByExample.ScatteredSpace X] :
    LocallyConnectedSpace X :=
  TopologyByExample.locallyConnectedSpace_of_biconnectedSpace_of_not_hasDispersionPoint_of_scatteredSpace h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-not-t0-implies-completely-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] (h2 : ¬(T0Space X)) :
    CompletelyNormalSpace X :=
  TopologyByExample.completelyNormalSpace_of_biconnected_not_t0 h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-not-t0-implies-finite» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] (h2 : ¬(T0Space X)) :
    Finite X :=
  TopologyByExample.BiconnectedSpace.finite_of_not_t0 h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-path-connected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [TopologyByExample.PathPreconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_pathPreconnectedSpace_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-product-has-subsingleton-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.BiconnectedSpace (X × Y)) → (Subsingleton X) ∨ (Subsingleton Y)) :=
  fun _ ↦ TopologyByExample.subsingleton_or_subsingleton_of_biconnected_prod

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_biconnectedSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-t2-implies-punctiform» (X : Type _) [TopologicalSpace X] [T2Space X] [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.PunctiformSpace X :=
  TopologyByExample.PolishSpaces.biconnected_t2_punctiform

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-t2-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [T2Space X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  TopologyByExample.BiconnectedSpace.totallyPathDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.biconnected-t2-locally-connected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.BiconnectedSpace X] [T2Space X] [LocallyConnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.BiconnectedSpace.subsingleton_of_locallyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.bihomogeneous-abelian-homeo-implies-torsion-homeo» (X : Type _) [TopologicalSpace X] [TopologyByExample.BihomogeneousSpace X] [TopologyByExample.AbelianHomeomorphismGroup X] :
    TopologyByExample.TorsionHomeomorphismGroup X :=
  TopologyByExample.HomeoGroups.bihomogeneous_abelian_torsion

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.bihomogeneous-implies-homogeneous» (X : Type _) [TopologicalSpace X] [TopologyByExample.BihomogeneousSpace X] :
    TopologyByExample.HomogeneousSpace X :=
  TopologyByExample.PolishSpaces.bihomogeneous_homogeneous

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.cardinality-c-implies-not-cardinality-less-than-c» (X : Type _) [TopologicalSpace X] (h1 : Cardinal.mk X = Cardinal.continuum) :
    ¬(Cardinal.mk X < Cardinal.continuum) :=
  TopologyByExample.cardinalityContinuum_not_less h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-abelian-homeo» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.AbelianHomeomorphismGroup (TopologyByExample.ClosedExtension X)) ↔ (TopologyByExample.AbelianHomeomorphismGroup X) :=
  TopologyByExample.HomeoGroups.closedExtension_abelian_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-biconnected-reflection» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace X) → (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension X)) → (TopologyByExample.BiconnectedSpace X)) :=
  fun _ _ ↦ TopologyByExample.ClosedExtension.biconnectedSpace_of_closedExtension

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-compact» (X : Type _) [TopologicalSpace X] :
    (CompactSpace (TopologyByExample.ClosedExtension X)) ↔ (CompactSpace X) :=
  TopologyByExample.ClosedExtension.compactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-countable» (X : Type _) [TopologicalSpace X] :
    (Countable (TopologyByExample.ClosedExtension X)) ↔ (Countable X) :=
  TopologyByExample.ClosedExtension.countable_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-countably-compact» (X : Type _) [TopologicalSpace X] :
    (CountablyCompactSpace (TopologyByExample.ClosedExtension X)) ↔ (CountablyCompactSpace X) :=
  TopologyByExample.ClosedExtension.countablyCompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-dispersion-point» (X : Type _) [TopologicalSpace X] :
    ((TotallyDisconnectedSpace X) → (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension X))) ∧ ((TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension X)) → (TotallyDisconnectedSpace X)) :=
  ⟨TopologyByExample.ClosedExtension.hasDispersionPoint_iff.mpr, TopologyByExample.ClosedExtension.hasDispersionPoint_iff.mp⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-finite» (X : Type _) [TopologicalSpace X] :
    (Finite (TopologyByExample.ClosedExtension X)) ↔ (Finite X) :=
  TopologyByExample.ClosedExtension.finite_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-first-countable» (X : Type _) [TopologicalSpace X] :
    (FirstCountableTopology (TopologyByExample.ClosedExtension X)) ↔ (FirstCountableTopology X) :=
  TopologyByExample.ClosedExtension.firstCountableTopology_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-has-closed-point» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasClosedPoint X] :
    TopologyByExample.HasClosedPoint (TopologyByExample.ClosedExtension X) :=
  TopologyByExample.hasClosedPoint_closedExtension

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-hereditarily-connected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.HereditarilyConnectedSpace (TopologyByExample.ClosedExtension X)) ↔ (TopologyByExample.HereditarilyConnectedSpace X) :=
  TopologyByExample.ClosedExtension.hereditarilyConnectedSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-hyperconnected» (X : Type _) [TopologicalSpace X] :
    ((PreirreducibleSpace (TopologyByExample.ClosedExtension X))) :=
  TopologyByExample.ClosedExtension.instPreirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-isolated-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasIsolatedPoint (TopologyByExample.ClosedExtension X))) :=
  TopologyByExample.ClosedExtension.hasIsolatedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-lindelof» (X : Type _) [TopologicalSpace X] :
    (LindelofSpace (TopologyByExample.ClosedExtension X)) ↔ (LindelofSpace X) :=
  TopologyByExample.ClosedExtension.lindelofSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyPathConnectedSpace (TopologyByExample.ClosedExtension X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-noetherian» (X : Type _) [TopologicalSpace X] :
    (TopologicalSpace.NoetherianSpace (TopologyByExample.ClosedExtension X)) ↔ (TopologicalSpace.NoetherianSpace X) :=
  TopologyByExample.ClosedExtension.noetherianSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-nonconstant-path-not-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension X)) → (TopologyByExample.TotallyPathDisconnectedSpace X)) :=
  fun h ↦ by
  by_contra hX
  exact TopologyByExample.ClosedExtension.not_arcConnectedSpace_of_not_totallyPathDisconnected hX h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-nonconstant-path-not-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension X)) → (TopologyByExample.TotallyPathDisconnectedSpace X)) :=
  fun h ↦ by
  by_contra hX
  exact TopologyByExample.ClosedExtension.not_locallyArcConnectedSpace_of_not_totallyPathDisconnected hX h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-arc-connected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_arcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-locally-arc-connected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_locallyArcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-normal» (X : Type _) [TopologicalSpace X] [Nontrivial X] :
    ((T1Space X) → (NormalSpace (TopologyByExample.ClosedExtension X)) → False) :=
  fun _ ↦ TopologyByExample.ClosedExtension.not_normalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-perfectly-normal» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((PerfectlyNormalSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-regular» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((RegularSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-t1» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T1Space (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_t1Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-t2» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T2Space (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-totally-disconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TotallyDisconnectedSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_totallyDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-totally-separated» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TotallySeparatedSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_totallySeparatedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-not-zero-dimensional» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((ZeroDimensionalSpace (TopologyByExample.ClosedExtension X)) → False) :=
  TopologyByExample.ClosedExtension.not_zeroDimensionalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-scattered» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension X)) ↔ (TopologyByExample.ScatteredSpace X) :=
  TopologyByExample.ClosedExtension.scatteredSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-second-countable» (X : Type _) [TopologicalSpace X] :
    (SecondCountableTopology (TopologyByExample.ClosedExtension X)) ↔ (SecondCountableTopology X) :=
  TopologyByExample.ClosedExtension.secondCountableTopology_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-separable» (X : Type _) [TopologicalSpace X] :
    ((TopologicalSpace.SeparableSpace (TopologyByExample.ClosedExtension X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-t0» (X : Type _) [TopologicalSpace X] :
    (T0Space (TopologyByExample.ClosedExtension X)) ↔ (T0Space X) :=
  TopologyByExample.ClosedExtension.t0Space_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-ultraconnected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedExtension X)) ↔ (TopologyByExample.UltraconnectedSpace X) :=
  TopologyByExample.ClosedExtension.ultraconnectedSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.closed-extension-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    (WeaklyLocallyCompactSpace (TopologyByExample.ClosedExtension X)) ↔ (WeaklyLocallyCompactSpace X) :=
  TopologyByExample.ClosedExtension.weaklyLocallyCompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-connected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-embeddable-in-real-line-cdh-implies-td» (X : Type _) [TopologicalSpace X] [CompactSpace X] [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.CountableDenseHomogeneousSpace X] :
    TotallyDisconnectedSpace X :=
  TopologyByExample.PolishSpaces.compact_embeddableInRealLine_cdh_totallyDisconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-hausdorff-implies-realcompact» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TopologyByExample.RealcompactSpace X :=
  TopologyByExample.RealcompactSpace.of_compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-implies-countably-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] :
    CountablyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-implies-locally-relatively-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] :
    TopologyByExample.LocallyRelativelyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-implies-paracompact» (X : Type _) [TopologicalSpace X] [CompactSpace X] :
    ParacompactSpace X :=
  TopologyByExample.paracompactSpace_of_compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-implies-sigma-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] :
    SigmaCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-implies-weakly-locally-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] :
    WeaklyLocallyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-linearly-orderable-first-countable-implies-hereditarily-paracompact» (X : Type _) [TopologicalSpace X] [CompactSpace X] (h2 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) [FirstCountableTopology X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
  TopologyByExample.CompactHausdorff.compact_linearlyOrderable_firstCountable_hereditarilyParacompact h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-metrizable-implies-dyadic» (X : Type _) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.DyadicSpace X :=
  TopologyByExample.CompactHausdorff.compact_metrizable_dyadic

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-normal-biconnected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [CompactSpace X] [NormalSpace X] [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_normalSpace_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-punctiform-implies-totally-disconnected» (X : Type _) [TopologicalSpace X] [CompactSpace X] [TopologyByExample.PunctiformSpace X] :
    TotallyDisconnectedSpace X :=
  TopologyByExample.compact_punctiform_totallyDisconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-scattered-implies-sequentially-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] [TopologyByExample.ScatteredSpace X] :
    SeqCompactSpace X :=
  TopologyByExample.OpenProblemTheorems.seqCompactSpace_of_compact_scattered

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t0-nonempty-implies-has-closed-point» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T0Space X] [Nonempty X] :
    TopologyByExample.HasClosedPoint X :=
  TopologyByExample.hasClosedPoint_of_compactSpace_t0Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t2-biconnected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t2-countable-implies-scattered» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Countable X] :
    TopologyByExample.ScatteredSpace X :=
  TopologyByExample.CompactHausdorff.compact_t2_countable_scattered

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t2-hereditarily-paracompact-implies-frechet-urysohn» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologyByExample.HereditarilyParacompactSpace X] :
    FrechetUrysohnSpace X :=
  TopologyByExample.CompactHausdorff.compact_t2_hereditarilyParacompact_frechetUrysohn

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t2-implies-normal» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    NormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-t2-scattered-first-countable-implies-countable» (X : Type _) [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologyByExample.ScatteredSpace X] [FirstCountableTopology X] :
    Countable X :=
  TopologyByExample.CompactHausdorff.compact_t2_scattered_firstCountable_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-ultraconnected-implies-sequentially-compact» (X : Type _) [TopologicalSpace X] [CompactSpace X] [TopologyByExample.UltraconnectedSpace X] :
    SeqCompactSpace X :=
  TopologyByExample.seqCompactSpace_of_compactSpace_of_ultraconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.compact-zero-dim-2nd-t1-no-iso-nonempty-implies-cdh» (X : Type _) [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] (h5 : ¬(TopologyByExample.HasIsolatedPoint X)) [Nonempty X] :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
  TopologyByExample.PolishSpaces.compact_zeroDimensional_secondCountable_t1_noIsolatedPoint_countableDenseHomogeneous h5

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.complete-linearly-orderable-implies-compact» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : CompleteLinearOrder X, letI := o; OrderTopology X) :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_exists_completeLinearOrder h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.complete-linearly-orderable-implies-linearly-orderable» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : CompleteLinearOrder X, letI := o; OrderTopology X) :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
  TopologyByExample.exists_linearOrder_of_exists_completeLinearOrder h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-metrizable-countable-implies-scattered» (X : Type _) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] [Countable X] :
    TopologyByExample.ScatteredSpace X :=
  TopologyByExample.PolishSpaces.completelyMetrizable_countable_scattered

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-metrizable-implies-baire» (X : Type _) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    BaireSpace X :=
  TopologyByExample.baireSpace_of_isCompletelyMetrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-metrizable-implies-metrizable» (X : Type _) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] :
    TopologicalSpace.MetrizableSpace X :=
  TopologyByExample.metrizableSpace_of_isCompletelyMetrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-metrizable-locally-connected-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.locallyPathConnectedSpace_of_completelyMetrizable_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-normal-connected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [CompletelyNormalSpace X] [PreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_completelyNormalSpace_preconnectedSpace_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-normal-implies-normal» (X : Type _) [TopologicalSpace X] [CompletelyNormalSpace X] :
    NormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-normal-locally-connected-scattered-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [CompletelyNormalSpace X] [LocallyConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.locallyPathConnectedSpace_of_completelyNormal_locallyConnected_scattered

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-regular-f-space-ccc-implies-extremally-disconnected» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] [TopologyByExample.FSpace X] (h3 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :
    ExtremallyDisconnected X :=
  TopologyByExample.CompactHausdorff.completelyRegular_fSpace_ccc_extremallyDisconnected h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-regular-implies-regular» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] :
    RegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-regular-t0-implies-functionally-hausdorff» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] [T0Space X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.completely-regular-t0-lindelof-implies-realcompact» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] [T0Space X] [LindelofSpace X] :
    TopologyByExample.RealcompactSpace X :=
  TopologyByExample.realcompactSpace_of_lindelofSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-countable-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [Countable X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_preconnectedSpace_of_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-embeddable-in-real-line-implies-locally-connected» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [TopologyByExample.EmbeddableInRealLine X] :
    LocallyConnectedSpace X :=
  TopologyByExample.PolishSpaces.connected_embeddableInRealLine_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-locally-arc-connected-hausdorff-implies-arc-connected» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] [T2Space X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_preconnected_locallyArcConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-locally-connected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-locally-path-connected-implies-path-connected» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [LocallyPathConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
  TopologyByExample.pathPreconnectedSpace_of_locallyPathConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-t1-has-isolated-point-implies-subsingleton» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [T1Space X] [TopologyByExample.HasIsolatedPoint X] :
    Subsingleton X :=
  TopologyByExample.PolishSpaces.connected_t1_hasIsolatedPoint_subsingleton

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-totally-disconnected-implies-discrete» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [TotallyDisconnectedSpace X] :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-totally-disconnected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [TotallyDisconnectedSpace X] :
    Subsingleton X :=
  subsingleton_of_preconnected_totallyDisconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.connected-zero-dimensional-implies-indiscrete» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [ZeroDimensionalSpace X] :
    IndiscreteTopology X :=
  TopologyByExample.indiscreteTopology_of_preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.contains-beta-nat-implies-not-completely-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.ContainsBetaNat X] :
    ¬(CompletelyNormalSpace X) :=
  TopologyByExample.CompactHausdorff.containsBetaNat_not_completelyNormal

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.contractible-implies-path-connected» (X : Type _) [TopologicalSpace X] [ContractibleSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
  TopologyByExample.PolishSpaces.contractible_pathPreconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-arc-connected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [Countable X] [TopologyByExample.ArcConnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_countable_of_arcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-chain-condition-discrete-implies-countable» (X : Type _) [TopologicalSpace X] (h1 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) [DiscreteTopology X] :
    Countable X :=
  TopologyByExample.countable_of_ccc_of_discreteTopology h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-completely-regular-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [Countable X] [CompletelyRegularSpace X] :
    ZeroDimensionalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-first-countable-implies-second-countable» (X : Type _) [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    SecondCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-implies-cardinality-less-than-c» (X : Type _) [TopologicalSpace X] [Countable X] :
    Cardinal.mk X < Cardinal.continuum :=
  TopologyByExample.countable_cardinalityLessThanContinuum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-implies-hereditarily-lindelof» (X : Type _) [TopologicalSpace X] [Countable X] :
    HereditarilyLindelofSpace X :=
  TopologyByExample.hereditarilyLindelofSpace_of_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-implies-lindelof» (X : Type _) [TopologicalSpace X] [Countable X] :
    LindelofSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-implies-separable» (X : Type _) [TopologicalSpace X] [Countable X] :
    TopologicalSpace.SeparableSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-implies-sigma-compact» (X : Type _) [TopologicalSpace X] [Countable X] :
    SigmaCompactSpace X :=
  TopologyByExample.sigmaCompactSpace_of_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-arc-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.ArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace (ℕ → X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-arc-connected-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.LocallyArcConnectedSpace X) → (TopologyByExample.LocallyArcConnectedSpace (ℕ → X))) :=
  fun h₁ h₂ ↦ @TopologyByExample.locallyArcConnectedSpace_pi ℕ (fun _ ↦ X) (fun _ ↦ inferInstance) (fun _ ↦ h₁) (fun _ ↦ h₂)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-compact» (X : Type _) [TopologicalSpace X] :
    (CompactSpace (ℕ → X)) ↔ (CompactSpace X) :=
  TopologyByExample.compactSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-completely-metrizable» (X : Type _) [TopologicalSpace X] :
    (TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → X)) ↔ (TopologicalSpace.IsCompletelyMetrizableSpace X) :=
  TopologyByExample.isCompletelyMetrizableSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-completely-normal» (X : Type _) [TopologicalSpace X] :
    ((CompletelyNormalSpace (ℕ → X)) → (CompletelyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.completelyNormalSpace_of_completelyNormalSpace_pi_nat

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-completely-regular» (X : Type _) [TopologicalSpace X] :
    (CompletelyRegularSpace (ℕ → X)) ↔ (CompletelyRegularSpace X) :=
  TopologyByExample.completelyRegularSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-connected» (X : Type _) [TopologicalSpace X] :
    (PreconnectedSpace (ℕ → X)) ↔ (PreconnectedSpace X) :=
  TopologyByExample.preconnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-discrete» (X : Type _) [TopologicalSpace X] :
    ((DiscreteTopology (ℕ → X)) → (Subsingleton X)) ∧ ((Subsingleton X) → (DiscreteTopology (ℕ → X))) :=
  ⟨TopologyByExample.discreteTopology_pi_nat_iff.1, TopologyByExample.discreteTopology_pi_nat_iff.2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-first-countable» (X : Type _) [TopologicalSpace X] :
    (FirstCountableTopology (ℕ → X)) ↔ (FirstCountableTopology X) :=
  TopologyByExample.firstCountableTopology_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-functionally-hausdorff» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.FunctionallyHausdorffSpace (ℕ → X)) ↔ (TopologyByExample.FunctionallyHausdorffSpace X) :=
  TopologyByExample.functionallyHausdorffSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint (ℕ → X))) :=
  TopologyByExample.countablePower_hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-homeo-obstructions» (X : Type _) [TopologicalSpace X] [Nontrivial X] :
    ((TopologyByExample.CountableHomeomorphismGroup (ℕ → X)) → False) ∧ ((TopologyByExample.TorsionHomeomorphismGroup (ℕ → X)) → False) ∧ ((TopologyByExample.AbelianHomeomorphismGroup (ℕ → X)) → False) ∧ ((TopologyByExample.UniquelyHomogeneousSpace (ℕ → X)) → False) :=
  ⟨TopologyByExample.HomeoGroups.countablePower_not_countableHomeo, TopologyByExample.HomeoGroups.countablePower_not_torsion, TopologyByExample.HomeoGroups.countablePower_not_abelian, TopologyByExample.HomeoGroups.countablePower_not_uniquelyHomogeneous⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-homogeneous» (X : Type _) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X] :
    TopologyByExample.HomogeneousSpace (ℕ → X) :=
  TopologyByExample.PolishSpaces.piNat_homogeneous

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-hyperconnected» (X : Type _) [TopologicalSpace X] :
    (PreirreducibleSpace (ℕ → X)) ↔ (PreirreducibleSpace X) :=
  TopologyByExample.preirreducibleSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-locally-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyConnectedSpace (ℕ → X)) → (LocallyConnectedSpace X)) ∧ ((LocallyConnectedSpace (ℕ → X)) → (PreconnectedSpace X)) ∧ ((LocallyConnectedSpace X) → (PreconnectedSpace X) → (LocallyConnectedSpace (ℕ → X))) :=
  ⟨fun h ↦ (TopologyByExample.locallyConnectedSpace_pi_nat_iff.1 h).1, fun h ↦ (TopologyByExample.locallyConnectedSpace_pi_nat_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.locallyConnectedSpace_pi_nat_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyPathConnectedSpace (ℕ → X)) → (LocallyPathConnectedSpace X)) ∧ ((LocallyPathConnectedSpace (ℕ → X)) → (TopologyByExample.PathPreconnectedSpace X)) ∧ ((LocallyPathConnectedSpace X) → (TopologyByExample.PathPreconnectedSpace X) → (LocallyPathConnectedSpace (ℕ → X))) :=
  ⟨fun h ↦ (TopologyByExample.locallyPathConnectedSpace_pi_nat_iff.1 h).1, fun h ↦ (TopologyByExample.locallyPathConnectedSpace_pi_nat_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.locallyPathConnectedSpace_pi_nat_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-metrizable» (X : Type _) [TopologicalSpace X] :
    (TopologicalSpace.MetrizableSpace (ℕ → X)) ↔ (TopologicalSpace.MetrizableSpace X) :=
  TopologyByExample.metrizableSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-normal» (X : Type _) [TopologicalSpace X] :
    ((NormalSpace (ℕ → X)) → (NormalSpace X)) :=
  fun _ ↦ TopologyByExample.normalSpace_of_normalSpace_pi_nat

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-not-cds-of-not-td» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasCountableDispersionSet (ℕ → X)) → (TotallyDisconnectedSpace X)) ∧ ((TopologyByExample.EmbeddableInRealLine (ℕ → X)) → (TotallyDisconnectedSpace X)) :=
  ⟨fun h ↦ Classical.byContradiction fun hntd ↦ TopologyByExample.PolishSpaces.piNat_not_hasCountableDispersionSet_of_not_totallyDisconnected hntd h, fun h ↦ Classical.byContradiction fun hntd ↦ TopologyByExample.PolishSpaces.piNat_not_embeddableInRealLine_of_not_totallyDisconnected hntd h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-path-connected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.PathPreconnectedSpace (ℕ → X)) ↔ (TopologyByExample.PathPreconnectedSpace X) :=
  TopologyByExample.pathPreconnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-perfectly-normal» (X : Type _) [TopologicalSpace X] :
    ((PerfectlyNormalSpace (ℕ → X)) → (PerfectlyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.perfectlyNormalSpace_of_perfectlyNormalSpace_pi_nat

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-regular» (X : Type _) [TopologicalSpace X] :
    (RegularSpace (ℕ → X)) ↔ (RegularSpace X) :=
  TopologyByExample.regularSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-scattered» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ScatteredSpace (ℕ → X)) → (Subsingleton X)) ∧ ((Subsingleton X) → (TopologyByExample.ScatteredSpace (ℕ → X))) :=
  ⟨TopologyByExample.scatteredSpace_pi_nat_iff.1, TopologyByExample.scatteredSpace_pi_nat_iff.2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-second-countable» (X : Type _) [TopologicalSpace X] :
    (SecondCountableTopology (ℕ → X)) ↔ (SecondCountableTopology X) :=
  TopologyByExample.secondCountableTopology_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-sequentially-compact» (X : Type _) [TopologicalSpace X] :
    (SeqCompactSpace (ℕ → X)) ↔ (SeqCompactSpace X) :=
  TopologyByExample.seqCompactSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-sigma-compact» (X : Type _) [TopologicalSpace X] :
    ((SigmaCompactSpace (ℕ → X)) → (CompactSpace X)) ∧ ((CompactSpace X) → (SigmaCompactSpace (ℕ → X))) :=
  ⟨TopologyByExample.sigmaCompactSpace_pi_nat_iff.1, TopologyByExample.sigmaCompactSpace_pi_nat_iff.2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-strongly-connected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.StronglyConnectedSpace (ℕ → X)) ↔ (TopologyByExample.StronglyConnectedSpace X) :=
  TopologyByExample.stronglyConnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-t0» (X : Type _) [TopologicalSpace X] :
    (T0Space (ℕ → X)) ↔ (T0Space X) :=
  TopologyByExample.t0Space_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-t1» (X : Type _) [TopologicalSpace X] :
    (T1Space (ℕ → X)) ↔ (T1Space X) :=
  TopologyByExample.t1Space_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-t2» (X : Type _) [TopologicalSpace X] :
    (T2Space (ℕ → X)) ↔ (T2Space X) :=
  TopologyByExample.t2Space_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-totally-disconnected» (X : Type _) [TopologicalSpace X] :
    (TotallyDisconnectedSpace (ℕ → X)) ↔ (TotallyDisconnectedSpace X) :=
  TopologyByExample.totallyDisconnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-totally-path-disconnected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.TotallyPathDisconnectedSpace (ℕ → X)) ↔ (TopologyByExample.TotallyPathDisconnectedSpace X) :=
  TopologyByExample.totallyPathDisconnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-totally-separated» (X : Type _) [TopologicalSpace X] :
    (TotallySeparatedSpace (ℕ → X)) ↔ (TotallySeparatedSpace X) :=
  TopologyByExample.totallySeparatedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-ultraconnected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.UltraconnectedSpace (ℕ → X)) ↔ (TopologyByExample.UltraconnectedSpace X) :=
  TopologyByExample.ultraconnectedSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-urysohn» (X : Type _) [TopologicalSpace X] :
    (T25Space (ℕ → X)) ↔ (T25Space X) :=
  TopologyByExample.t25Space_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((WeaklyLocallyCompactSpace (ℕ → X)) → (CompactSpace X)) ∧ ((CompactSpace X) → (WeaklyLocallyCompactSpace (ℕ → X))) :=
  ⟨TopologyByExample.weaklyLocallyCompactSpace_pi_nat_iff.1, TopologyByExample.weaklyLocallyCompactSpace_pi_nat_iff.2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-power-zero-dimensional» (X : Type _) [TopologicalSpace X] :
    (ZeroDimensionalSpace (ℕ → X)) ↔ (ZeroDimensionalSpace X) :=
  TopologyByExample.zeroDimensionalSpace_pi_nat_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-t1-implies-metacompact» (X : Type _) [TopologicalSpace X] [Countable X] [T1Space X] :
    TopologyByExample.MetacompactSpace X :=
  TopologyByExample.metacompactSpace_of_countable_of_t1Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-t1-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [Countable X] [T1Space X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countable-t1-normal-implies-perfectly-normal» (X : Type _) [TopologicalSpace X] [Countable X] [T1Space X] [NormalSpace X] :
    PerfectlyNormalSpace X :=
  TopologyByExample.perfectlyNormalSpace_of_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-fully-t4-implies-compact» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] [TopologyByExample.FullyT4Space X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_countablyCompactSpace_of_fullyT4Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-implies-limit-point-compact» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
  TopologyByExample.limitPointCompact_of_countablyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-implies-pseudocompact» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] :
    TopologyByExample.PseudocompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-perfectly-normal-implies-first-countable» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] [PerfectlyNormalSpace X] :
    FirstCountableTopology X :=
  TopologyByExample.firstCountableTopology_of_countablyCompactSpace_of_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-regular-implies-baire» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] [RegularSpace X] :
    BaireSpace X :=
  TopologyByExample.baireSpace_of_countablyCompactSpace_of_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-compact-sigma-locally-finite-base-implies-second-countable» (X : Type _) [TopologicalSpace X] [CountablyCompactSpace X] [TopologyByExample.SigmaLocallyFiniteBase X] :
    SecondCountableTopology X :=
  TopologyByExample.secondCountableTopology_of_sigmaLocallyFiniteBase_of_countablyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-paracompact-hyperconnected-implies-countably-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.CountablyParacompactSpace X] [PreirreducibleSpace X] :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_countablyParacompactSpace_of_preirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.countably-paracompact-implies-countably-metacompact» (X : Type _) [TopologicalSpace X] [TopologyByExample.CountablyParacompactSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.cw-complex-implies-locally-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    LocallyConnectedSpace X :=
  TopologyByExample.CWComplexes.cw_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.cw-complex-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.CWComplexes.cw_locallyPathConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.cw-complex-implies-t2» (X : Type _) [TopologicalSpace X] [TopologyByExample.CWComplexSpace X] :
    T2Space X :=
  TopologyByExample.CWComplexes.cw_t2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-compact-implies-finite» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] [CompactSpace X] :
    Finite X :=
  finite_of_compact_of_discrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-connected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] [PreconnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_discreteTopology_of_preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-hfpp-implies-subsingleton» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] [TopologyByExample.HomeomorphismFixedPointProperty X] :
    Subsingleton X :=
  TopologyByExample.HomeoGroups.discrete_hfpp_subsingleton

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-compact-open-homeo-group» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
  TopologyByExample.HomeoGroups.discrete_compactOpenHomeoGroup

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-completely-metrizable» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
  TopologyByExample.isCompletelyMetrizableSpace_of_discreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-countable-dense-homogeneous» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.CountableDenseHomogeneousSpace X :=
  TopologyByExample.PolishSpaces.countableDenseHomogeneous_of_discrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-extremally-disconnected» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    ExtremallyDisconnected X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-fully-t4» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.FullyT4Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-linearly-orderable» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder :=
  TopologyByExample.discrete_linearlyOrderable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-locally-arc-connected» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-locally-connected» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    LocallyConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-metrizable» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologicalSpace.MetrizableSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-scattered» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.ScatteredSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-strongly-2-homogeneous» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    TopologyByExample.StronglyTwoHomogeneousSpace X :=
  TopologyByExample.HomeoGroups.discrete_stronglyTwoHomogeneous

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-weakly-locally-compact» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    WeaklyLocallyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] :
    ZeroDimensionalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.discrete-indiscrete-implies-subsingleton» (X : Type _) [TopologicalSpace X] [DiscreteTopology X] [IndiscreteTopology X] :
    Subsingleton X :=
  subsingleton_iff_discrete_and_indiscrete.2 ⟨inferInstance, inferInstance⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-implies-biconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.BiconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-implies-countable-dispersion-set» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.HasCountableDispersionSet X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-locally-connected-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.locallyPathConnectedSpace_of_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-locally-connected-implies-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
  TopologyByExample.pathConnectedSpace_of_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-locally-connected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dispersion-point-not-t0-implies-indiscrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasDispersionPoint X] (h2 : ¬(T0Space X)) :
    IndiscreteTopology X :=
  TopologyByExample.indiscreteTopology_of_hasDispersionPoint_not_t0 h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.dyadic-implies-ccc» (X : Type _) [TopologicalSpace X] [TopologyByExample.DyadicSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  TopologyByExample.CompactHausdorff.dyadic_ccc

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.embeddable-in-real-line-homogeneous-not-td-implies-group» (X : Type _) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.HomogeneousSpace X] (h3 : ¬(TotallyDisconnectedSpace X)) :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
  TopologyByExample.PolishSpaces.embeddableInRealLine_homogeneous_not_totallyDisconnected_admitsTopologicalGroupStructure h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.embeddable-in-real-line-implies-second-countable» (X : Type _) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine X] :
    SecondCountableTopology X :=
  TopologyByExample.embeddableInRealLine_secondCountable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.embeddable-in-real-line-not-punctiform-implies-not-rigid» (X : Type _) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine X] (h2 : ¬(TopologyByExample.PunctiformSpace X)) :
    ¬(TopologyByExample.RigidSpace X) :=
  TopologyByExample.PolishSpaces.embeddableInRealLine_not_punctiform_not_rigid h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.embeddable-in-real-line-nowhere-locally-compact-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [TopologyByExample.EmbeddableInRealLine X] [TopologyByExample.NowhereLocallyCompactSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.PolishSpaces.embeddableInRealLine_nowhereLocallyCompact_zeroDimensional

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.extremally-disconnected-connected-implies-hyperconnected» (X : Type _) [TopologicalSpace X] [ExtremallyDisconnected X] [PreconnectedSpace X] :
    PreirreducibleSpace X :=
  TopologyByExample.preirreducibleSpace_of_extremallyDisconnected_of_preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.extremally-disconnected-semiregular-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [ExtremallyDisconnected X] [TopologyByExample.SemiregularSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.zeroDimensionalSpace_of_extremallyDisconnected_of_semiregularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.extremally-disconnected-t2-implies-sequentially-discrete» (X : Type _) [TopologicalSpace X] [ExtremallyDisconnected X] [T2Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
  TopologyByExample.SequentiallyDiscreteSpace.of_extremallyDisconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.extremally-disconnected-t2-implies-totally-separated» (X : Type _) [TopologicalSpace X] [ExtremallyDisconnected X] [T2Space X] :
    TotallySeparatedSpace X :=
  TopologyByExample.ExtremallyDisconnected.totallySeparatedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.f-space-compact-t2-infinite-implies-contains-beta-nat» (X : Type _) [TopologicalSpace X] [TopologyByExample.FSpace X] [CompactSpace X] [T2Space X] (h4 : ¬(Finite X)) :
    TopologyByExample.ContainsBetaNat X :=
  TopologyByExample.CompactHausdorff.fSpace_compact_t2_infinite_containsBetaNat h4

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.f-space-completely-regular-t2-implies-not-has-nontrivial-convergent-sequence» (X : Type _) [TopologicalSpace X] [TopologyByExample.FSpace X] [CompletelyRegularSpace X] [T2Space X] :
    ¬(TopologyByExample.HasNontrivialConvergentSequence X) :=
  TopologyByExample.CompactHausdorff.fSpace_completelyRegular_t2_not_hasNontrivialConvergentSequence

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-implies-alexandrov» (X : Type _) [TopologicalSpace X] [Finite X] :
    AlexandrovDiscrete X :=
  Finite.toAlexandrovDiscrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-implies-compact» (X : Type _) [TopologicalSpace X] [Finite X] :
    CompactSpace X :=
  Finite.compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-implies-compact-open-homeo-group» (X : Type _) [TopologicalSpace X] [Finite X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
  TopologyByExample.finite_compactOpenHomeoGroup

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-implies-countable» (X : Type _) [TopologicalSpace X] [Finite X] :
    Countable X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-implies-second-countable» (X : Type _) [TopologicalSpace X] [Finite X] :
    SecondCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.finite-t0-implies-scattered» (X : Type _) [TopologicalSpace X] [Finite X] [T0Space X] :
    TopologyByExample.ScatteredSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.first-countable-implies-frechet-urysohn» (X : Type _) [TopologicalSpace X] [FirstCountableTopology X] :
    FrechetUrysohnSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.first-countable-t2-countably-compact-implies-regular» (X : Type _) [TopologicalSpace X] [FirstCountableTopology X] [T2Space X] [CountablyCompactSpace X] :
    RegularSpace X :=
  TopologyByExample.regularSpace_of_firstCountableTopology_of_countablyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.fixed-point-property-embeddable-in-real-line-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.FixedPointProperty X] [TopologyByExample.EmbeddableInRealLine X] :
    CompactSpace X :=
  TopologyByExample.PolishSpaces.fixedPointProperty_embeddableInRealLine_compact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.fixed-point-property-implies-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.FixedPointProperty X] :
    PreconnectedSpace X :=
  TopologyByExample.PolishSpaces.fixedPointProperty_preconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.frechet-urysohn-implies-sequential» (X : Type _) [TopologicalSpace X] [FrechetUrysohnSpace X] :
    SequentialSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.fully-t4-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [TopologyByExample.FullyT4Space X] :
    TopologyByExample.CountablyParacompactSpace X :=
  TopologyByExample.FullyT4Space.countablyParacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.fully-t4-implies-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.FullyT4Space X] :
    NormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.functionally-hausdorff-implies-urysohn» (X : Type _) [TopologicalSpace X] [TopologyByExample.FunctionallyHausdorffSpace X] :
    T25Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hausdorff-locally-path-connected-implies-locally-arc-connected» (X : Type _) [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
  TopologyByExample.locallyArcConnectedSpace_of_t2_locallyPathConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hausdorff-path-connected-implies-arc-connected» (X : Type _) [TopologicalSpace X] [T2Space X] [TopologyByExample.PathPreconnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_t2_pathPreconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-connected-fully-t4-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyConnectedSpace X] [TopologyByExample.FullyT4Space X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_hereditarilyConnectedSpace_of_fullyT4Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-connected-implies-completely-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyConnectedSpace X] :
    CompletelyNormalSpace X :=
  TopologyByExample.HereditarilyConnectedSpace.completelyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-connected-implies-hyperconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyConnectedSpace X] :
    PreirreducibleSpace X :=
  TopologyByExample.HereditarilyConnectedSpace.preirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-connected-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyConnectedSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.HereditarilyConnectedSpace.locallyPathConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-connected-implies-ultraconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyConnectedSpace X] :
    TopologyByExample.UltraconnectedSpace X :=
  TopologyByExample.HereditarilyConnectedSpace.ultraconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-lindelof-implies-countable-chain-condition» (X : Type _) [TopologicalSpace X] [HereditarilyLindelofSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  TopologyByExample.countableChainCondition_of_hereditarilyLindelofSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-lindelof-regular-implies-hereditarily-paracompact» (X : Type _) [TopologicalSpace X] [HereditarilyLindelofSpace X] [RegularSpace X] :
    TopologyByExample.HereditarilyParacompactSpace X :=
  TopologyByExample.CompactHausdorff.hereditarilyLindelof_regular_hereditarilyParacompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-lindelof-scattered-implies-countable» (X : Type _) [TopologicalSpace X] [HereditarilyLindelofSpace X] [TopologyByExample.ScatteredSpace X] :
    Countable X :=
  TopologyByExample.ScatteredSpace.countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hereditarily-paracompact-ccc-normal-t1-implies-perfectly-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.HereditarilyParacompactSpace X] (h2 : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) [NormalSpace X] [T1Space X] :
    PerfectlyNormalSpace X :=
  TopologyByExample.CompactHausdorff.hereditarilyParacompact_ccc_normal_t1_perfectlyNormal h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.homogeneous-has-dispersion-point-t1-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X] [TopologyByExample.HasDispersionPoint X] [T1Space X] :
    Subsingleton X :=
  TopologyByExample.PolishSpaces.homogeneous_hasDispersionPoint_t1_subsingleton

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.homogeneous-has-isolated-point-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.HomogeneousSpace X] [TopologyByExample.HasIsolatedPoint X] :
    DiscreteTopology X :=
  TopologyByExample.PolishSpaces.homogeneous_hasIsolatedPoint_discrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-completely-normal-implies-hereditarily-connected» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] [CompletelyNormalSpace X] :
    TopologyByExample.HereditarilyConnectedSpace X :=
  TopologyByExample.hereditarilyConnectedSpace_of_preirreducibleSpace_of_completelyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-implies-countable-chain-condition» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  TopologyByExample.countableChainCondition_of_preirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-implies-extremally-disconnected» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] :
    ExtremallyDisconnected X :=
  TopologyByExample.extremallyDisconnected_of_preirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-regular-implies-indiscrete» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] [RegularSpace X] :
    IndiscreteTopology X :=
  TopologyByExample.indiscreteTopology_of_preirreducibleSpace_of_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.hyperconnected-t2-implies-subsingleton» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] [T2Space X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_preirreducibleSpace_of_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-arc-connected-implies-locally-arc-connected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] [TopologyByExample.ArcConnectedSpace X] :
    TopologyByExample.LocallyArcConnectedSpace X :=
  TopologyByExample.ArcExampleCoverage.indiscrete_local_general

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-connected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    PreconnectedSpace X :=
  TopologyByExample.IndiscreteTopology.preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-compact» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    CompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-hyperconnected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    PreirreducibleSpace X :=
  TopologyByExample.preirreducibleSpace_of_indiscreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    LocallyPathConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-noetherian» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologicalSpace.NoetherianSpace X :=
  TopologyByExample.indiscrete_noetherianSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-path-connected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.PathPreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-second-countable» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    SecondCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-sequentially-compact» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    SeqCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-ultraconnected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    TopologyByExample.UltraconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    ZeroDimensionalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-locally-arc-connected-implies-arc-connected» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_indiscrete_of_locallyArcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (TopologyByExample.ArcConnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.arcConnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.arcConnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-compact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompactSpace X) → (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (CompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.compactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.compactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-completely-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompletelyNormalSpace X) → (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (CompletelyNormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.completelyNormalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.completelyNormalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-completely-regular» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompletelyRegularSpace X) → (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (CompletelyRegularSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.completelyRegularSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.completelyRegularSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (PreconnectedSpace X) → (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (PreconnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.preconnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.preconnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-countably-metacompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.CountablyMetacompactSpace X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (TopologyByExample.CountablyMetacompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.countablyMetacompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.countablyMetacompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-first-countable» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (FirstCountableTopology X) → (FirstCountableTopology (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (FirstCountableTopology (TopologyByExample.IndiscreteLoopBlowUp X)) → (FirstCountableTopology X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.firstCountableTopology_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.firstCountableTopology_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteLoopBlowUp X))) :=
  TopologyByExample.IndiscreteLoopBlowUp.hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-locally-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (LocallyConnectedSpace X) → (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (LocallyConnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.locallyConnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.locallyConnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (LocallyPathConnectedSpace X) → (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (LocallyPathConnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.locallyPathConnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.locallyPathConnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (NormalSpace X) → (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (NormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.normalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.normalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-biconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_biconnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_locallyArcConnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-strongly-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_stronglyConnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-t0» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (T0Space (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_t0Space h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-totally-path-disconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_totallyPathDisconnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-not-zero-dimensional» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.not_zeroDimensionalSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-paracompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (ParacompactSpace X) → (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (ParacompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.paracompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.paracompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.PathPreconnectedSpace X) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (TopologyByExample.PathPreconnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.pathPreconnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.pathPreconnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-perfectly-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (PerfectlyNormalSpace X) → (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (PerfectlyNormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.perfectlyNormalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.perfectlyNormalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-regular» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (RegularSpace X) → (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (RegularSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.regularSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.regularSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-second-countable» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (SecondCountableTopology X) → (SecondCountableTopology (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (SecondCountableTopology (TopologyByExample.IndiscreteLoopBlowUp X)) → (SecondCountableTopology X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.secondCountableTopology_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.secondCountableTopology_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-loop-blowup-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (WeaklyLocallyCompactSpace X) → (WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteLoopBlowUp X)) → (WeaklyLocallyCompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.weaklyLocallyCompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteLoopBlowUp.weaklyLocallyCompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-perfectly-normal» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] :
    PerfectlyNormalSpace X :=
  TopologyByExample.IndiscreteTopology.perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-t0-implies-subsingleton» (X : Type _) [TopologicalSpace X] [IndiscreteTopology X] [T0Space X] :
    Subsingleton X :=
  subsingleton_iff_indiscreteTopology.2 inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-compact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompactSpace X) → (CompactSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompactSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (CompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.compactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.compactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-completely-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompletelyNormalSpace X) → (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (CompletelyNormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.completelyNormalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.completelyNormalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-completely-regular» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (CompletelyRegularSpace X) → (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (CompletelyRegularSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.completelyRegularSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.completelyRegularSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (PreconnectedSpace X) → (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (PreconnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.preconnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.preconnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-countably-metacompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.CountablyMetacompactSpace X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (TopologyByExample.CountablyMetacompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.countablyMetacompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.countablyMetacompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-first-countable» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (FirstCountableTopology X) → (FirstCountableTopology (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (FirstCountableTopology (TopologyByExample.IndiscreteTailBlowUp X)) → (FirstCountableTopology X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.firstCountableTopology_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.firstCountableTopology_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.IndiscreteTailBlowUp X))) :=
  TopologyByExample.IndiscreteTailBlowUp.hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-locally-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (LocallyConnectedSpace X) → (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (LocallyConnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.locallyConnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.locallyConnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (LocallyPathConnectedSpace X) → (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (LocallyPathConnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.locallyPathConnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.locallyPathConnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (NormalSpace X) → (NormalSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (NormalSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (NormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.normalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.normalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_arcConnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-biconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_biconnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_locallyArcConnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-strongly-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_stronglyConnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-t0» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (T0Space (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_t0Space h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-totally-path-disconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_totallyPathDisconnectedSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-not-zero-dimensional» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp X)) → False) :=
  fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.not_zeroDimensionalSpace h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-paracompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (ParacompactSpace X) → (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (ParacompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.paracompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.paracompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.PathPreconnectedSpace X) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (TopologyByExample.PathPreconnectedSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.pathPreconnectedSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.pathPreconnectedSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-perfectly-normal» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (PerfectlyNormalSpace X) → (PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (PerfectlyNormalSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.perfectlyNormalSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.perfectlyNormalSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-regular» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (RegularSpace X) → (RegularSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (RegularSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (RegularSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.regularSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.regularSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.indiscrete-tail-blowup-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (WeaklyLocallyCompactSpace X) → (WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteTailBlowUp X))) ∧ ((TopologyByExample.HasClosedPoint X) → (WeaklyLocallyCompactSpace (TopologyByExample.IndiscreteTailBlowUp X)) → (WeaklyLocallyCompactSpace X)) :=
  ⟨fun hX h1 ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.weaklyLocallyCompactSpace_iff.mpr h1, fun hX h ↦ by let := hX; exact TopologyByExample.IndiscreteTailBlowUp.weaklyLocallyCompactSpace_iff.mp h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.isolated-point-implies-second-category» (X : Type _) [TopologicalSpace X] [TopologyByExample.HasIsolatedPoint X] :
    ¬ IsMeagre (Set.univ : Set X) :=
  TopologyByExample.not_isMeagre_univ_of_hasIsolatedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.jones-lemma-implies-not-countably-paracompact» (X : Type _) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (h2 : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :
    ¬(TopologyByExample.CountablyParacompactSpace X) :=
  TopologyByExample.not_countablyParacompactSpace_of_exists_closed_discrete_continuum_le h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.jones-lemma-implies-not-normal» (X : Type _) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] (h2 : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ Cardinal.continuum ≤ Cardinal.mk s) :
    ¬(NormalSpace X) :=
  TopologyByExample.not_normalSpace_of_exists_closed_discrete_continuum_le h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.kc-implies-coherent» (X : Type _) [TopologicalSpace X] [TopologyByExample.KCSpace X] :
    TopologyByExample.CoherentSpace X :=
  TopologyByExample.coherentSpace_of_kcSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.kc-implies-well-filtered» (X : Type _) [TopologicalSpace X] [TopologyByExample.KCSpace X] :
    TopologyByExample.WellFilteredSpace X :=
  TopologyByExample.wellFilteredSpace_of_kcSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.lindelof-countably-compact-implies-compact» (X : Type _) [TopologicalSpace X] [LindelofSpace X] [CountablyCompactSpace X] :
    CompactSpace X :=
  LindelofSpace.compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.lindelof-countably-paracompact-implies-paracompact» (X : Type _) [TopologicalSpace X] [LindelofSpace X] [TopologyByExample.CountablyParacompactSpace X] :
    ParacompactSpace X :=
  TopologyByExample.paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.lindelof-perfectly-normal-implies-hereditarily-lindelof» (X : Type _) [TopologicalSpace X] [LindelofSpace X] [PerfectlyNormalSpace X] :
    HereditarilyLindelofSpace X :=
  TopologyByExample.hereditarilyLindelofSpace_of_lindelofSpace_of_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.lindelof-weakly-locally-compact-implies-sigma-compact» (X : Type _) [TopologicalSpace X] [LindelofSpace X] [WeaklyLocallyCompactSpace X] :
    SigmaCompactSpace X :=
  TopologyByExample.sigmaCompactSpace_of_lindelofSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.linearly-orderable-connected-implies-locally-connected» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) [PreconnectedSpace X] :
    LocallyConnectedSpace X :=
  TopologyByExample.locallyConnectedSpace_of_exists_linearOrder h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.linearly-orderable-connected-separable-implies-second-countable» (X : Type _) [TopologicalSpace X] [PreconnectedSpace X] [TopologicalSpace.SeparableSpace X] (h3 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    SecondCountableTopology X :=
  TopologyByExample.secondCountableTopology_of_linearlyOrderable_of_preconnected_of_separable h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.linearly-orderable-countably-compact-implies-sequentially-compact» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) [CountablyCompactSpace X] :
    SeqCompactSpace X :=
  TopologyByExample.seqCompactSpace_of_exists_linearOrder h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.linearly-orderable-implies-completely-normal» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    CompletelyNormalSpace X :=
  by obtain ⟨o, h⟩ := h1; have : OrderTopology X := h; exact OrderTopology.completelyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.linearly-orderable-implies-t2» (X : Type _) [TopologicalSpace X] (h1 : ∃ o : LinearOrder X, @OrderTopology X _ o.toPreorder) :
    T2Space X :=
  TopologyByExample.t2Space_of_exists_linearOrder h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-arc-connected-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    LocallyPathConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-arc-connected-less-than-continuum-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.LocallyArcConnectedSpace X] (h2 : Cardinal.mk X < Cardinal.continuum) :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_locallyArcConnectedSpace_of_cardinalityLessThanContinuum h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-arc-connected-scattered-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.LocallyArcConnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_locallyArcConnectedSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-compact-implies-weakly-locally-compact» (X : Type _) [TopologicalSpace X] [LocallyCompactSpace X] :
    WeaklyLocallyCompactSpace X :=
  TopologyByExample.weaklyLocallyCompactSpace_of_locallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-completely-metrizable-totally-path-disconnected-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] [LocallyConnectedSpace X] [TopologyByExample.TotallyPathDisconnectedSpace X] :
    DiscreteTopology X :=
  TopologyByExample.PolishSpaces.locallyConnected_completelyMetrizable_totallyPathDisconnected_discrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-totally-disconnected-implies-discrete» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] [TotallyDisconnectedSpace X] :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_locallyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-zero-dimensional-implies-alexandrov» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] [ZeroDimensionalSpace X] :
    AlexandrovDiscrete X :=
  TopologyByExample.alexandrovDiscrete_of_locallyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-zero-dimensional-implies-locally-path-connected» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] [ZeroDimensionalSpace X] :
    LocallyPathConnectedSpace X :=
  TopologyByExample.locallyPathConnectedSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-zero-dimensional-implies-paracompact» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] [ZeroDimensionalSpace X] :
    ParacompactSpace X :=
  TopologyByExample.paracompactSpace_of_locallyConnectedSpace_of_zeroDimensionalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-connected-zero-dimensional-implies-perfectly-normal» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] [ZeroDimensionalSpace X] :
    PerfectlyNormalSpace X :=
  TopologyByExample.perfectlyNormalSpace_of_locallyConnected_zeroDimensional

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-path-connected-implies-locally-connected» (X : Type _) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    LocallyConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.locally-relatively-compact-implies-weakly-locally-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.LocallyRelativelyCompactSpace X] :
    WeaklyLocallyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metacompact-implies-countably-metacompact» (X : Type _) [TopologicalSpace X] [TopologyByExample.MetacompactSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-first-countable» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    FirstCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-paracompact» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    ParacompactSpace X :=
  TopologyByExample.paracompactSpace_of_pseudoMetrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-perfectly-normal» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    PerfectlyNormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-regular» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    RegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-sigma-locally-finite-base» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.SigmaLocallyFiniteBase X :=
  TopologyByExample.sigmaLocallyFiniteBase_of_metrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-submetrizable» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    TopologyByExample.SubmetrizableSpace X :=
  TopologyByExample.SubmetrizableSpace.of_metrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-implies-t2» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    T2Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.metrizable-weakly-locally-compact-implies-completely-metrizable» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [WeaklyLocallyCompactSpace X] :
    TopologicalSpace.IsCompletelyMetrizableSpace X :=
  TopologyByExample.isCompletelyMetrizableSpace_of_metrizableSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.noetherian-implies-compact» (X : Type _) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] :
    CompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonempty-subsingleton-implies-admits-topological-group-structure» (X : Type _) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.AdmitsTopologicalGroupStructure X :=
  TopologyByExample.PolishSpaces.nonempty_subsingleton_admitsTopologicalGroupStructure

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonempty-subsingleton-implies-contractible» (X : Type _) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    ContractibleSpace X :=
  TopologyByExample.PolishSpaces.nonempty_subsingleton_contractible

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonempty-subsingleton-implies-dispersion-point» (X : Type _) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.HasDispersionPoint X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonempty-subsingleton-implies-fixed-point-property» (X : Type _) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.FixedPointProperty X :=
  TopologyByExample.PolishSpaces.nonempty_subsingleton_fixedPointProperty

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonempty-subsingleton-implies-has-isolated-point» (X : Type _) [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    TopologyByExample.HasIsolatedPoint X :=
  TopologyByExample.PolishSpaces.nonempty_subsingleton_hasIsolatedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.nonmeagre-hyperconnected-countably-metacompact-implies-countably-compact» (X : Type _) [TopologicalSpace X] (h1 : ¬ IsMeagre (Set.univ : Set X)) [PreirreducibleSpace X] [TopologyByExample.CountablyMetacompactSpace X] :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_countablyMetacompact_of_nonmeagre h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-connected-locally-arc-connected-implies-arc-connected» (X : Type _) [TopologicalSpace X] [NormalSpace X] [PreconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_normal_preconnected_locallyArcConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-countably-metacompact-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [NormalSpace X] [TopologyByExample.CountablyMetacompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
  TopologyByExample.countablyParacompactSpace_of_normal_countablyMetacompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-hausdorff-sigma-compact-totally-disconnected-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [NormalSpace X] [T2Space X] [SigmaCompactSpace X] [TotallyDisconnectedSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.SigmaCompactSeparation.zeroDimensionalSpace_of_sigmaCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-paracompact-connected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] [PreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_normalSpace_of_paracompactSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-pseudocompact-implies-limit-point-compact» (X : Type _) [TopologicalSpace X] [NormalSpace X] [TopologyByExample.PseudocompactSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
  TopologyByExample.limitPointCompact_of_normalSpace_of_pseudocompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-r0-implies-completely-regular» (X : Type _) [TopologicalSpace X] [NormalSpace X] [R0Space X] :
    CompletelyRegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.normal-strongly-connected-implies-ultraconnected» (X : Type _) [TopologicalSpace X] [NormalSpace X] [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.UltraconnectedSpace X :=
  TopologyByExample.ultraconnectedSpace_of_normalSpace_of_stronglyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.not-t1-biconnected-not-dispersion-implies-completely-normal» (X : Type _) [TopologicalSpace X] (h1 : ¬(T1Space X)) [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    CompletelyNormalSpace X :=
  TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion h1 h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.not-t1-biconnected-not-dispersion-implies-finite» (X : Type _) [TopologicalSpace X] (h1 : ¬(T1Space X)) [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    Finite X :=
  TopologyByExample.finite_of_not_t1_biconnected_not_dispersion h1 h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.omega-bounded-implies-countably-compact» (X : Type _) [TopologicalSpace X] (h1 : ∀ s : Set X, s.Countable → IsCompact (closure s)) :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_omegaBounded h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-compact» (X : Type _) [TopologicalSpace X] :
    ((CompactSpace (OnePoint X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-completely-normal-of-t2» (X : Type _) [TopologicalSpace X] :
    ((CompletelyNormalSpace X) → (T2Space X) → (WeaklyLocallyCompactSpace X) → (CompletelyNormalSpace (OnePoint X))) :=
  fun _ _ _ ↦ TopologyByExample.completelyNormalSpace_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-completely-regular» (X : Type _) [TopologicalSpace X] :
    ((CompletelyRegularSpace (OnePoint X)) → (CompletelyRegularSpace X)) :=
  fun _ ↦ TopologyByExample.completelyRegularSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-completely-regular-iff» (X : Type _) [TopologicalSpace X] :
    ((T1Space X) → (CompletelyRegularSpace (OnePoint X)) → (T2Space X)) ∧ ((T1Space X) → (CompletelyRegularSpace (OnePoint X)) → (WeaklyLocallyCompactSpace X)) ∧ ((T2Space X) → (WeaklyLocallyCompactSpace X) → (CompletelyRegularSpace (OnePoint X))) :=
  ⟨fun _ h ↦ (TopologyByExample.completelyRegularSpace_onePoint_iff.1 h).1, fun _ h ↦ (TopologyByExample.completelyRegularSpace_onePoint_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.completelyRegularSpace_onePoint_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-connected» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace X) → (CompactSpace X) ∨ (PreconnectedSpace (OnePoint X))) :=
  fun _ ↦ TopologyByExample.compactSpace_or_preconnectedSpace_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-contains-beta-nat-reflects» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ContainsBetaNat (OnePoint X)) → (TopologyByExample.ContainsBetaNat X)) :=
  TopologyByExample.onePoint_containsBetaNat_reflects

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-countable» (X : Type _) [TopologicalSpace X] :
    (Countable (OnePoint X)) ↔ (Countable X) :=
  TopologyByExample.countable_onePoint_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-countable-chain-condition» (X : Type _) [TopologicalSpace X] :
    (∀ S : Set (Set (OnePoint X)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ↔ (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  TopologyByExample.ccc_onePoint_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-dispersion-point» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace (OnePoint X)) → (TotallyDisconnectedSpace X) → (TopologyByExample.HasDispersionPoint (OnePoint X))) :=
  fun _ _ ↦ TopologyByExample.hasDispersionPoint_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-extremally-disconnected» (X : Type _) [TopologicalSpace X] :
    ((ExtremallyDisconnected (OnePoint X)) → (ExtremallyDisconnected X)) :=
  fun _ ↦ TopologyByExample.extremallyDisconnected_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-finite» (X : Type _) [TopologicalSpace X] :
    (Finite (OnePoint X)) ↔ (Finite X) :=
  TopologyByExample.OnePoint.finite_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint (OnePoint X))) :=
  TopologyByExample.onePoint_hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-locally-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyConnectedSpace (OnePoint X)) → (LocallyConnectedSpace X)) :=
  fun _ ↦ TopologyByExample.locallyConnectedSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyPathConnectedSpace (OnePoint X)) → (LocallyPathConnectedSpace X)) :=
  fun _ ↦ TopologyByExample.locallyPathConnectedSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-normal» (X : Type _) [TopologicalSpace X] :
    ((T1Space X) → (NormalSpace (OnePoint X)) → (T2Space X)) ∧ ((T1Space X) → (NormalSpace (OnePoint X)) → (WeaklyLocallyCompactSpace X)) ∧ ((T2Space X) → (WeaklyLocallyCompactSpace X) → (NormalSpace (OnePoint X))) :=
  ⟨fun _ h ↦ (TopologyByExample.normalSpace_onePoint_iff.1 h).1, fun _ h ↦ (TopologyByExample.normalSpace_onePoint_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.normalSpace_onePoint_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-not-completely-normal» (X : Type _) [TopologicalSpace X] :
    ((CompletelyNormalSpace (OnePoint X)) → (NormalSpace X)) :=
  fun h ↦ by_contra fun hn ↦ TopologyByExample.not_completelyNormalSpace_onePoint hn h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-not-discrete» (X : Type _) [TopologicalSpace X] :
    ((DiscreteTopology (OnePoint X)) → (CompactSpace X)) :=
  fun h ↦ by_contra fun hc ↦ TopologyByExample.not_discreteTopology_onePoint_of_not_compactSpace hc h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-perfectly-normal» (X : Type _) [TopologicalSpace X] :
    ((PerfectlyNormalSpace (OnePoint X)) → (PerfectlyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.perfectlyNormalSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-polish-clauses» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.NowhereLocallyCompactSpace (OnePoint X)) → False) ∧ ((TopologyByExample.HasCountableDispersionSet X) → (TopologyByExample.HasCountableDispersionSet (OnePoint X))) ∧ ((TopologyByExample.CountableDimensionalSpace X) → (TopologyByExample.CountableDimensionalSpace (OnePoint X))) ∧ ((DiscreteTopology X) → (Countable X) → (TopologyByExample.EmbeddableInRealLine (OnePoint X))) :=
  ⟨TopologyByExample.PolishSpaces.onePoint_not_nowhereLocallyCompact, fun h ↦ by let := h; exact TopologyByExample.PolishSpaces.onePoint_hasCountableDispersionSet, fun h ↦ by let := h; exact TopologyByExample.PolishSpaces.onePoint_countableDimensional, fun h1 h2 ↦ by let := h1; let := h2; exact TopologyByExample.PolishSpaces.onePoint_embeddableInRealLine_of_discrete_countable⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-regular» (X : Type _) [TopologicalSpace X] :
    ((RegularSpace (OnePoint X)) → (RegularSpace X)) :=
  fun _ ↦ TopologyByExample.regularSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-regular-iff» (X : Type _) [TopologicalSpace X] :
    ((T1Space X) → (RegularSpace (OnePoint X)) → (T2Space X)) ∧ ((T1Space X) → (RegularSpace (OnePoint X)) → (WeaklyLocallyCompactSpace X)) ∧ ((T2Space X) → (WeaklyLocallyCompactSpace X) → (RegularSpace (OnePoint X))) :=
  ⟨fun _ h ↦ (TopologyByExample.regularSpace_onePoint_iff.1 h).1, fun _ h ↦ (TopologyByExample.regularSpace_onePoint_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.regularSpace_onePoint_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-scattered» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.ScatteredSpace (OnePoint X)) ↔ (TopologyByExample.ScatteredSpace X) :=
  TopologyByExample.scatteredSpace_onePoint_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-t0» (X : Type _) [TopologicalSpace X] :
    (T0Space (OnePoint X)) ↔ (T0Space X) :=
  TopologyByExample.t0Space_onePoint_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-t1» (X : Type _) [TopologicalSpace X] :
    (T1Space (OnePoint X)) ↔ (T1Space X) :=
  TopologyByExample.t1Space_onePoint_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-t2» (X : Type _) [TopologicalSpace X] :
    ((T2Space (OnePoint X)) → (T2Space X)) ∧ ((T2Space (OnePoint X)) → (WeaklyLocallyCompactSpace X)) ∧ ((T2Space X) → (WeaklyLocallyCompactSpace X) → (T2Space (OnePoint X))) :=
  ⟨fun h ↦ (TopologyByExample.t2Space_onePoint_iff.1 h).1, fun h ↦ (TopologyByExample.t2Space_onePoint_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.t2Space_onePoint_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-totally-disconnected» (X : Type _) [TopologicalSpace X] :
    ((TotallyDisconnectedSpace (OnePoint X)) → (TotallyDisconnectedSpace X)) :=
  fun _ ↦ TopologyByExample.totallyDisconnectedSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-totally-path-disconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.TotallyPathDisconnectedSpace (OnePoint X)) → (TopologyByExample.TotallyPathDisconnectedSpace X)) :=
  fun _ ↦ TopologyByExample.totallyPathDisconnectedSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-totally-separated» (X : Type _) [TopologicalSpace X] :
    ((TotallySeparatedSpace (OnePoint X)) → (TotallySeparatedSpace X)) :=
  fun _ ↦ TopologyByExample.totallySeparatedSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-urysohn» (X : Type _) [TopologicalSpace X] :
    ((T25Space (OnePoint X)) → (T2Space X)) ∧ ((T25Space (OnePoint X)) → (WeaklyLocallyCompactSpace X)) ∧ ((T2Space X) → (WeaklyLocallyCompactSpace X) → (T25Space (OnePoint X))) :=
  ⟨fun h ↦ (TopologyByExample.t25Space_onePoint_iff.1 h).1, fun h ↦ (TopologyByExample.t25Space_onePoint_iff.1 h).2, fun h₁ h₂ ↦ TopologyByExample.t25Space_onePoint_iff.2 ⟨h₁, h₂⟩⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-zero-dimensional» (X : Type _) [TopologicalSpace X] :
    ((ZeroDimensionalSpace (OnePoint X)) → (ZeroDimensionalSpace X)) :=
  fun _ ↦ TopologyByExample.zeroDimensionalSpace_of_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.one-point-compactification-zero-dimensional-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((ZeroDimensionalSpace X) → (WeaklyLocallyCompactSpace X) → (ZeroDimensionalSpace (OnePoint X))) :=
  fun _ _ ↦ TopologyByExample.zeroDimensionalSpace_onePoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-abelian-homeo» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.AbelianHomeomorphismGroup (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.AbelianHomeomorphismGroup X) :=
  TopologyByExample.HomeoGroups.openExtension_abelian_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-arc-connected» (X : Type _) [TopologicalSpace X] [Nontrivial X] :
    ((TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension X))) :=
  fun _ ↦ TopologyByExample.OpenExtension.arcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-biconnected-reflection» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace X) → (TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension X)) → (TopologyByExample.BiconnectedSpace X)) :=
  fun _ _ ↦ TopologyByExample.OpenExtension.biconnectedSpace_of_openExtension

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-coherent» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.CoherentSpace (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.CoherentSpace X) :=
  TopologyByExample.OpenExtension.coherentSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-compact» (X : Type _) [TopologicalSpace X] :
    ((CompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.instCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-completely-normal» (X : Type _) [TopologicalSpace X] :
    (CompletelyNormalSpace (TopologyByExample.OpenExtension X)) ↔ (CompletelyNormalSpace X) :=
  TopologyByExample.OpenExtension.completelyNormalSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-connected» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.preconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-countable» (X : Type _) [TopologicalSpace X] :
    (Countable (TopologyByExample.OpenExtension X)) ↔ (Countable X) :=
  TopologyByExample.OpenExtension.countable_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-countably-compact» (X : Type _) [TopologicalSpace X] :
    ((CountablyCompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.countablyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-countably-paracompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.CountablyParacompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.countablyParacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-dispersion-point» (X : Type _) [TopologicalSpace X] :
    ((TotallyDisconnectedSpace X) → (TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension X))) ∧ ((TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension X)) → (TotallyDisconnectedSpace X)) :=
  ⟨TopologyByExample.OpenExtension.hasDispersionPoint_iff.mpr, TopologyByExample.OpenExtension.hasDispersionPoint_iff.mp⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-extremally-disconnected» (X : Type _) [TopologicalSpace X] :
    ((ExtremallyDisconnected (TopologyByExample.OpenExtension X)) → (PreirreducibleSpace X)) ∧ ((PreirreducibleSpace X) → (ExtremallyDisconnected (TopologyByExample.OpenExtension X))) :=
  ⟨TopologyByExample.OpenExtension.extremallyDisconnected_iff.1, TopologyByExample.OpenExtension.extremallyDisconnected_iff.2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-finite» (X : Type _) [TopologicalSpace X] :
    (Finite (TopologyByExample.OpenExtension X)) ↔ (Finite X) :=
  TopologyByExample.OpenExtension.finite_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-first-countable» (X : Type _) [TopologicalSpace X] :
    (FirstCountableTopology (TopologyByExample.OpenExtension X)) ↔ (FirstCountableTopology X) :=
  TopologyByExample.OpenExtension.firstCountableTopology_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-frechet-urysohn-reflects» (X : Type _) [TopologicalSpace X] :
    ((FrechetUrysohnSpace (TopologyByExample.OpenExtension X)) → (FrechetUrysohnSpace X)) :=
  TopologyByExample.openExtension_frechetUrysohn_reflects

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.hasClosedPoint_openExtension

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-hereditarily-connected» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.HereditarilyConnectedSpace (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.HereditarilyConnectedSpace X) :=
  TopologyByExample.OpenExtension.hereditarilyConnectedSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-hereditarily-paracompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HereditarilyParacompactSpace X) → (TopologyByExample.HereditarilyParacompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.openExtension_hereditarilyParacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.LocallyArcConnectedSpace X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension X)) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension X))) ∧ ((TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension X)) → (TopologyByExample.LocallyArcConnectedSpace X)) ∧ ((TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension X)) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension X))) :=
  ⟨fun hX hA ↦ TopologyByExample.OpenExtension.locallyArcConnectedSpace_iff.mpr ⟨hX, hA⟩,
 fun h ↦ (TopologyByExample.OpenExtension.locallyArcConnectedSpace_iff.mp h).1,
 fun h ↦ (TopologyByExample.OpenExtension.locallyArcConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-locally-compact» (X : Type _) [TopologicalSpace X] :
    (LocallyCompactSpace (TopologyByExample.OpenExtension X)) ↔ (LocallyCompactSpace X) :=
  TopologyByExample.OpenExtension.locallyCompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-locally-connected» (X : Type _) [TopologicalSpace X] :
    (LocallyConnectedSpace (TopologyByExample.OpenExtension X)) ↔ (LocallyConnectedSpace X) :=
  TopologyByExample.OpenExtension.locallyConnectedSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    (LocallyPathConnectedSpace (TopologyByExample.OpenExtension X)) ↔ (LocallyPathConnectedSpace X) :=
  TopologyByExample.OpenExtension.locallyPathConnectedSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-noetherian» (X : Type _) [TopologicalSpace X] :
    (TopologicalSpace.NoetherianSpace (TopologyByExample.OpenExtension X)) ↔ (TopologicalSpace.NoetherianSpace X) :=
  TopologyByExample.OpenExtension.noetherianSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-nonconstant-path-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension X))) :=
  fun _ ↦ by
  by_cases h : TopologyByExample.TotallyPathDisconnectedSpace X
  · exact Or.inl h
  · exact Or.inr (TopologyByExample.OpenExtension.arcConnectedSpace_of_not_totallyPathDisconnected h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-normal» (X : Type _) [TopologicalSpace X] :
    ((NormalSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.normalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-arc-connected-of-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.TotallyPathDisconnectedSpace X) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension X)) → False) :=
  fun _ ↦ TopologyByExample.OpenExtension.not_arcConnectedSpace_of_totallyPathDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-completely-metrizable» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_isCompletelyMetrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-completely-regular» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((CompletelyRegularSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_completelyRegularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-discrete» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((DiscreteTopology (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_discreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-functionally-hausdorff» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_functionallyHausdorffSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-metrizable» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_metrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-perfectly-normal» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((PerfectlyNormalSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-regular» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((RegularSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-t1» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T1Space (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_t1Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-t2» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T2Space (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-totally-disconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TotallyDisconnectedSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_totallyDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_totallyPathDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-totally-separated» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TotallySeparatedSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_totallySeparatedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-urysohn» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T25Space (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_t25Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-not-zero-dimensional» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((ZeroDimensionalSpace (TopologyByExample.OpenExtension X)) → False) :=
  TopologyByExample.OpenExtension.not_zeroDimensionalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-paracompact» (X : Type _) [TopologicalSpace X] :
    ((ParacompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.paracompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.pathPreconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-scattered» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.ScatteredSpace X) :=
  TopologyByExample.OpenExtension.scatteredSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-second-countable» (X : Type _) [TopologicalSpace X] :
    (SecondCountableTopology (TopologyByExample.OpenExtension X)) ↔ (SecondCountableTopology X) :=
  TopologyByExample.OpenExtension.secondCountableTopology_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-semiregular-subspace» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.SemiregularSpace (TopologyByExample.OpenExtension X)) → (TopologyByExample.SemiregularSpace X)) :=
  fun _ ↦ TopologyByExample.OpenExtension.semiregularSpace_of_semiregularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-separable» (X : Type _) [TopologicalSpace X] :
    (TopologicalSpace.SeparableSpace (TopologyByExample.OpenExtension X)) ↔ (TopologicalSpace.SeparableSpace X) :=
  TopologyByExample.OpenExtension.separableSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-sober» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.SoberSpace (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.SoberSpace X) :=
  TopologyByExample.OpenExtension.soberSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-strongly-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.stronglyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-t0» (X : Type _) [TopologicalSpace X] :
    (T0Space (TopologyByExample.OpenExtension X)) ↔ (T0Space X) :=
  TopologyByExample.OpenExtension.t0Space_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-ultraconnected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.UltraconnectedSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.instUltraconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((WeaklyLocallyCompactSpace (TopologyByExample.OpenExtension X))) :=
  TopologyByExample.OpenExtension.weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-extension-well-filtered» (X : Type _) [TopologicalSpace X] :
    (TopologyByExample.WellFilteredSpace (TopologyByExample.OpenExtension X)) ↔ (TopologyByExample.WellFilteredSpace X) :=
  TopologyByExample.OpenExtension.wellFilteredSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.open-sets-meet-locally-connected» (X : Type _) [TopologicalSpace X] [PreirreducibleSpace X] :
    LocallyConnectedSpace X :=
  TopologyByExample.locallyConnectedSpace_of_preirreducibleSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.p-space-connected-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PSpace X] [PreconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.PSpace.stronglyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.p-space-functionally-hausdorff-totally-separated» (X : Type _) [TopologicalSpace X] [TopologyByExample.PSpace X] [TopologyByExample.FunctionallyHausdorffSpace X] :
    TotallySeparatedSpace X :=
  TopologyByExample.PSpace.totallySeparatedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.p-space-regular-zero-dimensional» (X : Type _) [TopologicalSpace X] [TopologyByExample.PSpace X] [RegularSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.PSpace.zeroDimensionalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.p-space-sequentially-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X] :
    TopologyByExample.SequentiallyDiscreteSpace X :=
  TopologyByExample.PSpace.sequentiallyDiscreteSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.p-space-weakly-locally-compact-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.PSpace X] [T1Space X] [WeaklyLocallyCompactSpace X] :
    DiscreteTopology X :=
  TopologyByExample.PSpace.discreteTopology_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-countably-compact-implies-compact» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] [CountablyCompactSpace X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_paracompactSpace_of_countablyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-implies-metacompact» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] :
    TopologyByExample.MetacompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-regular-implies-normal» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] [RegularSpace X] :
    NormalSpace X :=
  TopologyByExample.normalSpace_of_paracompactSpace_of_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-scattered-dispersion-point-implies-compact» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] [TopologyByExample.ScatteredSpace X] [TopologyByExample.HasDispersionPoint X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_paracompactSpace_of_scatteredSpace_of_hasDispersionPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-t2-implies-normal» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] :
    NormalSpace X :=
  TopologyByExample.normalSpace_of_paracompactSpace_of_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.paracompact-t2-scattered-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [ParacompactSpace X] [T2Space X] [TopologyByExample.ScatteredSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.zeroDimensionalSpace_of_paracompactSpace_of_t2Space_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.path-connected-implies-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace X] :
    PreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.path-connected-scattered-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.ScatteredSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  TopologyByExample.stronglyConnectedSpace_of_pathPreconnectedSpace_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.path-dispersion-not-hyperconnected-implies-ultraconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.HasDispersionPoint X] (h3 : ¬(PreirreducibleSpace X)) :
    TopologyByExample.UltraconnectedSpace X :=
  TopologyByExample.ultraconnectedSpace_of_path_dispersion_not_preirreducible h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.path-dispersion-not-locally-path-connected-implies-ultraconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.HasDispersionPoint X] (h3 : ¬(LocallyPathConnectedSpace X)) :
    TopologyByExample.UltraconnectedSpace X :=
  TopologyByExample.ultraconnectedSpace_of_path_dispersion_not_locallyPathConnected h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-compact» (X : Type _) [TopologicalSpace X] :
    (CompactSpace (TopologyByExample.PathlessCone X)) ↔ (CompactSpace X) :=
  TopologyByExample.PathlessCone.compactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-completely-normal-reflection» (X : Type _) [TopologicalSpace X] :
    ((CompletelyNormalSpace (TopologyByExample.PathlessCone X)) → (CompletelyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.PathlessCone.completelyNormalSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-completely-regular» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] :
    CompletelyRegularSpace (TopologyByExample.PathlessCone X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-completely-regular-reflection» (X : Type _) [TopologicalSpace X] :
    ((CompletelyRegularSpace (TopologyByExample.PathlessCone X)) → (CompletelyRegularSpace X)) :=
  fun _ ↦ TopologyByExample.PathlessCone.completelyRegularSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-connected» (X : Type _) [TopologicalSpace X] :
    ((PreconnectedSpace (TopologyByExample.PathlessCone X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-countably-metacompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.CountablyMetacompactSpace X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone X))) :=
  fun _ ↦ TopologyByExample.PathlessCone.countablyMetacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-countably-metacompact-reflection» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone X)) → (TopologyByExample.CountablyMetacompactSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.PathlessCone.countablyMetacompactSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-functionally-hausdorff» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.FunctionallyHausdorffSpace X) → (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone X))) ∧ ((TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone X)) → (TopologyByExample.FunctionallyHausdorffSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.PathlessCone.functionallyHausdorffSpace, fun _ ↦ TopologyByExample.PathlessCone.functionallyHausdorffSpace_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.PathlessCone X))) :=
  TopologyByExample.hasClosedPoint_pathlessCone

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-locally-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyConnectedSpace X) → (LocallyConnectedSpace (TopologyByExample.PathlessCone X))) :=
  fun _ ↦ TopologyByExample.PathlessCone.locallyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-locally-connected-reflection» (X : Type _) [TopologicalSpace X] :
    ((LocallyConnectedSpace (TopologyByExample.PathlessCone X)) → (LocallyConnectedSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.PathlessCone.locallyConnectedSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-normal-reflection» (X : Type _) [TopologicalSpace X] :
    ((NormalSpace (TopologyByExample.PathlessCone X)) → (TopologyByExample.CountablyParacompactSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.PathlessCone.countablyParacompactSpace_of_normalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-not-biconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((T2Space X) → (TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone X)) → False) :=
  fun h hb ↦ by let := h; exact TopologyByExample.PathlessCone.not_biconnectedSpace hb

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-not-countable-chain-condition» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((∀ S : Set (Set (TopologyByExample.PathlessCone X)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) → False) :=
  TopologyByExample.PathlessCone.not_countableChainCondition

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-paracompact» (X : Type _) [TopologicalSpace X] :
    (ParacompactSpace (TopologyByExample.PathlessCone X)) ↔ (ParacompactSpace X) :=
  TopologyByExample.PathlessCone.paracompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-paths» (X : Type _) [TopologicalSpace X] [TopologyByExample.TotallyPathDisconnectedSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-perfectly-normal-reflection» (X : Type _) [TopologicalSpace X] :
    ((PerfectlyNormalSpace (TopologyByExample.PathlessCone X)) → (PerfectlyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.PathlessCone.perfectlyNormalSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-pseudocompact-reflection» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.PseudocompactSpace (TopologyByExample.PathlessCone X)) → (TopologyByExample.PseudocompactSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.PathlessCone.pseudocompactSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-regular» (X : Type _) [TopologicalSpace X] :
    ((RegularSpace X) → (RegularSpace (TopologyByExample.PathlessCone X))) ∧ ((RegularSpace (TopologyByExample.PathlessCone X)) → (RegularSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.PathlessCone.regularSpace, fun _ ↦ TopologyByExample.PathlessCone.regularSpace_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-t0» (X : Type _) [TopologicalSpace X] :
    ((T0Space X) → (T0Space (TopologyByExample.PathlessCone X))) ∧ ((T0Space (TopologyByExample.PathlessCone X)) → (T0Space X)) :=
  ⟨fun _ ↦ TopologyByExample.PathlessCone.t0Space, fun _ ↦ TopologyByExample.PathlessCone.t0Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-t1» (X : Type _) [TopologicalSpace X] :
    ((T1Space X) → (T1Space (TopologyByExample.PathlessCone X))) ∧ ((T1Space (TopologyByExample.PathlessCone X)) → (T1Space X)) :=
  ⟨fun _ ↦ TopologyByExample.PathlessCone.t1Space, fun _ ↦ TopologyByExample.PathlessCone.t1Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-t2» (X : Type _) [TopologicalSpace X] [T2Space X] :
    T2Space (TopologyByExample.PathlessCone X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-t2-reflection» (X : Type _) [TopologicalSpace X] :
    ((T2Space (TopologyByExample.PathlessCone X)) → (T2Space X)) :=
  fun _ ↦ TopologyByExample.PathlessCone.t2Space_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-urysohn» (X : Type _) [TopologicalSpace X] :
    ((T25Space X) → (T25Space (TopologyByExample.PathlessCone X))) ∧ ((T25Space (TopologyByExample.PathlessCone X)) → (T25Space X)) :=
  ⟨fun _ ↦ TopologyByExample.PathlessCone.t25Space, fun _ ↦ TopologyByExample.PathlessCone.t25Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pathless-cone-weakly-locally-compact-reflection» (X : Type _) [TopologicalSpace X] :
    ((WeaklyLocallyCompactSpace (TopologyByExample.PathlessCone X)) → (CompactSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.PathlessCone.compactSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.perfectly-normal-implies-completely-normal» (X : Type _) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    CompletelyNormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.perfectly-normal-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    TopologyByExample.CountablyParacompactSpace X :=
  TopologyByExample.countablyParacompactSpace_of_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.perfectly-normal-implies-r0» (X : Type _) [TopologicalSpace X] [PerfectlyNormalSpace X] :
    R0Space X :=
  TopologyByExample.r0Space_of_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.ArcConnectedSpace X] [TopologyByExample.ArcConnectedSpace Y] :
    TopologyByExample.ArcConnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-arc-connected-ultraconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.UltraconnectedSpace Y) → (TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.TotallyPathDisconnectedSpace X) ∨ (TopologyByExample.ArcConnectedSpace (X × Y))) :=
  fun _ _ ↦ by
  by_cases h : TopologyByExample.TotallyPathDisconnectedSpace X
  · exact Or.inl h
  · exact Or.inr
      (TopologyByExample.arcConnectedSpace_prod_ultraconnected_of_not_totallyPathDisconnected h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-cardinality-less-than-c» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] (h1 : Cardinal.mk X < Cardinal.continuum) (h2 : Cardinal.mk Y < Cardinal.continuum) :
    Cardinal.mk (X × Y) < Cardinal.continuum :=
  TopologyByExample.ExactCardinalityTransfers.prod_less h1 h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-cds-polish-clauses» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((BaireSpace X) → (T1Space X) → (TopologyByExample.HasCountableDispersionSet (X × Y)) → (TopologyByExample.HasIsolatedPoint X) ∨ (TotallyDisconnectedSpace Y)) ∧ ((BaireSpace Y) → (T1Space Y) → (TopologyByExample.HasCountableDispersionSet (X × Y)) → (TotallyDisconnectedSpace X) ∨ (TopologyByExample.HasIsolatedPoint Y)) ∧ ((Countable X) → (TotallyDisconnectedSpace X) → (TopologyByExample.HasCountableDispersionSet Y) → (TopologyByExample.HasCountableDispersionSet (X × Y))) ∧ ((TopologyByExample.HasCountableDispersionSet X) → (Countable Y) → (TotallyDisconnectedSpace Y) → (TopologyByExample.HasCountableDispersionSet (X × Y))) :=
  ⟨fun h1 h2 h3 ↦ by let := h1; let := h2; exact (Classical.em (TopologyByExample.HasIsolatedPoint X)).imp id fun hX ↦ by_contra fun hY ↦ TopologyByExample.PolishSpaces.prod_not_hasCountableDispersionSet_of_baire_noIsolatedPoint_not_td hX hY h3, fun h1 h2 h3 ↦ by let := h1; let := h2; exact (Classical.em (TotallyDisconnectedSpace X)).imp id fun hX ↦ by_contra fun hY ↦ TopologyByExample.PolishSpaces.prod_not_hasCountableDispersionSet_of_not_td_baire_noIsolatedPoint hX hY h3, fun h1 h2 h3 ↦ by let := h1; let := h2; let := h3; exact TopologyByExample.PolishSpaces.prod_hasCountableDispersionSet_of_countable_td_cds, fun h1 h2 h3 ↦ by let := h1; let := h2; let := h3; exact TopologyByExample.PolishSpaces.prod_hasCountableDispersionSet_of_cds_countable_td⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (CompactSpace (X × Y)) ↔ (CompactSpace X) ∧ (CompactSpace Y) :=
  TopologyByExample.compactSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-compact.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] :
    CompactSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-compact-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((CompactSpace X) → (ParacompactSpace Y) → (ParacompactSpace (X × Y))) :=
  fun _ _ ↦ TopologyByExample.paracompactSpace_prod_of_compactSpace_left

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-compact-perfectly-normal-second-countable-second» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((CompactSpace X) → (T2Space X) → (PerfectlyNormalSpace X) → (CompactSpace Y) → (T2Space Y) → (PerfectlyNormalSpace Y) → (SecondCountableTopology Y) → (PerfectlyNormalSpace (X × Y))) :=
  fun _ _ _ _ _ _ _ ↦ TopologyByExample.perfectlyNormalSpace_prod_of_secondCountable_right

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologicalSpace.IsCompletelyMetrizableSpace (X × Y)) ↔ (TopologicalSpace.IsCompletelyMetrizableSpace X) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace Y) :=
  TopologyByExample.isCompletelyMetrizableSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-metrizable.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.IsCompletelyMetrizableSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace Y] :
    TopologicalSpace.IsCompletelyMetrizableSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-normal-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.completelyNormalSpace_of_completelyNormalSpace_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-normal-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace Y)) :=
  fun _ ↦ TopologyByExample.completelyNormalSpace_of_completelyNormalSpace_prod_right (X := X)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (CompletelyRegularSpace (X × Y)) ↔ (CompletelyRegularSpace X) ∧ (CompletelyRegularSpace Y) :=
  TopologyByExample.completelyRegularSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-completely-regular.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [CompletelyRegularSpace X] [CompletelyRegularSpace Y] :
    CompletelyRegularSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (PreconnectedSpace (X × Y)) ↔ (PreconnectedSpace X) ∧ (PreconnectedSpace Y) :=
  TopologyByExample.preconnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-connected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace X] [PreconnectedSpace Y] :
    PreconnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (Countable (X × Y)) ↔ (Countable X) ∧ (Countable Y) :=
  TopologyByExample.countable_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countable.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Countable X] [Countable Y] :
    Countable (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-compact-compact-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((CountablyCompactSpace X) → (CompactSpace Y) → (CountablyCompactSpace (X × Y))) ∧ ((CompactSpace X) → (CountablyCompactSpace Y) → (CountablyCompactSpace (X × Y))) :=
  ⟨fun _ _ ↦ TopologyByExample.countablyCompactSpace_prod_of_compact_right, fun _ _ ↦ TopologyByExample.countablyCompactSpace_prod_of_compact_left⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-compact-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((CountablyCompactSpace (X × Y)) → (CountablyCompactSpace X)) :=
  fun _ ↦ TopologyByExample.countablyCompactSpace_of_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-metacompact-compact-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.CountablyMetacompactSpace X) → (CompactSpace Y) → (TopologyByExample.CountablyMetacompactSpace (X × Y))) ∧ ((CompactSpace X) → (TopologyByExample.CountablyMetacompactSpace Y) → (TopologyByExample.CountablyMetacompactSpace (X × Y))) :=
  ⟨fun _ _ ↦ TopologyByExample.countablyMetacompactSpace_prod_compact, fun _ _ ↦ TopologyByExample.countablyMetacompactSpace_compact_prod⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-metacompact-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((TopologyByExample.CountablyMetacompactSpace (X × Y)) → (TopologyByExample.CountablyMetacompactSpace X)) :=
  TopologyByExample.countablyMetacompactSpace_of_prod_left

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-metacompact-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((TopologyByExample.CountablyMetacompactSpace (X × Y)) → (TopologyByExample.CountablyMetacompactSpace Y)) :=
  TopologyByExample.countablyMetacompactSpace_of_prod_right

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-countably-paracompact-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((TopologyByExample.CountablyParacompactSpace (X × Y)) → (TopologyByExample.CountablyParacompactSpace X)) :=
  TopologyByExample.countablyParacompactSpace_of_countablyParacompactSpace_prod_left

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-discrete-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology (X × Y)) → (DiscreteTopology X)) :=
  fun _ ↦ TopologyByExample.discreteTopology_of_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-discrete-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((DiscreteTopology (X × Y)) → (DiscreteTopology Y)) :=
  fun _ ↦ TopologyByExample.discreteTopology_of_prod_right (X := X)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-finite» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (Finite (X × Y)) ↔ (Finite X) ∧ (Finite Y) :=
  TopologyByExample.finite_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-finite.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Finite X] [Finite Y] :
    Finite (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-first-countable-not-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((T1Space Y) → (FirstCountableTopology Y) → (CompletelyNormalSpace (X × Y)) → (PerfectlyNormalSpace X) ∨ (DiscreteTopology Y)) ∧ ((T1Space X) → (FirstCountableTopology X) → (CompletelyNormalSpace (X × Y)) → (PerfectlyNormalSpace Y) ∨ (DiscreteTopology X)) :=
  ⟨fun _ _ h ↦ by
  by_contra! hbad
  exact TopologyByExample.not_completelyNormalSpace_prod_of_firstCountable hbad.1 hbad.2 h,
 fun _ _ h ↦ by
  by_contra! hbad
  exact TopologyByExample.not_completelyNormalSpace_prod_of_firstCountable_left hbad.1 hbad.2 h⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-functionally-hausdorff» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.FunctionallyHausdorffSpace (X × Y)) ↔ (TopologyByExample.FunctionallyHausdorffSpace X) ∧ (TopologyByExample.FunctionallyHausdorffSpace Y) :=
  TopologyByExample.functionallyHausdorffSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-functionally-hausdorff.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.FunctionallyHausdorffSpace X] [TopologyByExample.FunctionallyHausdorffSpace Y] :
    TopologyByExample.FunctionallyHausdorffSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-has-closed-point» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.HasClosedPoint X] [TopologyByExample.HasClosedPoint Y] :
    TopologyByExample.HasClosedPoint (X × Y) :=
  TopologyByExample.hasClosedPoint_prod

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-hyperconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (PreirreducibleSpace (X × Y)) ↔ (PreirreducibleSpace X) ∧ (PreirreducibleSpace Y) :=
  TopologyByExample.preirreducibleSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-hyperconnected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [PreirreducibleSpace X] [PreirreducibleSpace Y] :
    PreirreducibleSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((IndiscreteTopology Y) → (CompletelyNormalSpace X) → (CompletelyNormalSpace (X × Y))) ∧ ((IndiscreteTopology Y) → (CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_indiscreteTopology.2, fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_indiscreteTopology.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-countably-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((IndiscreteTopology Y) → (TopologyByExample.CountablyParacompactSpace X) → (TopologyByExample.CountablyParacompactSpace (X × Y))) ∧ ((IndiscreteTopology Y) → (TopologyByExample.CountablyParacompactSpace (X × Y)) → (TopologyByExample.CountablyParacompactSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_indiscreteTopology.2, fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_indiscreteTopology.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-left-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((IndiscreteTopology X) → (CompletelyNormalSpace Y) → (CompletelyNormalSpace (X × Y))) ∧ ((IndiscreteTopology X) → (CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_indiscreteTopology_left.2, fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_indiscreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-left-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((IndiscreteTopology X) → (NormalSpace Y) → (NormalSpace (X × Y))) ∧ ((IndiscreteTopology X) → (NormalSpace (X × Y)) → (NormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_indiscreteTopology_left.2, fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_indiscreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-left-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((IndiscreteTopology X) → (PerfectlyNormalSpace Y) → (PerfectlyNormalSpace (X × Y))) ∧ ((IndiscreteTopology X) → (PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_indiscreteTopology_left.2, fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_indiscreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-locally-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y] :
    ((TopologyByExample.ArcConnectedSpace Y) → (TopologyByExample.LocallyArcConnectedSpace Y) → (IndiscreteTopology X) → (TopologyByExample.LocallyArcConnectedSpace (X × Y))) :=
  fun _ _ _ ↦ TopologyByExample.locallyArcConnectedSpace_indiscrete_prod_arcConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((IndiscreteTopology Y) → (NormalSpace X) → (NormalSpace (X × Y))) ∧ ((IndiscreteTopology Y) → (NormalSpace (X × Y)) → (NormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_indiscreteTopology.2, fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_indiscreteTopology.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-indiscrete-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((IndiscreteTopology Y) → (PerfectlyNormalSpace X) → (PerfectlyNormalSpace (X × Y))) ∧ ((IndiscreteTopology Y) → (PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_indiscreteTopology.2, fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_indiscreteTopology.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-large-indiscrete-locally-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((LocallyPathConnectedSpace Y) → (IndiscreteTopology X) → (Cardinal.mk X < Cardinal.continuum) ∨ (TopologyByExample.LocallyArcConnectedSpace (X × Y))) :=
  fun _ _ ↦ by
  by_cases h : Cardinal.mk X < Cardinal.continuum
  · exact Or.inl h
  · exact Or.inr (TopologyByExample.locallyArcConnectedSpace_indiscrete_prod_of_not_small h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-lindelof-compact-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((LindelofSpace X) → (CompactSpace Y) → (LindelofSpace (X × Y))) ∧ ((CompactSpace X) → (LindelofSpace Y) → (LindelofSpace (X × Y))) :=
  ⟨fun _ _ ↦ TopologyByExample.lindelofSpace_prod_of_compactSpace, fun _ _ ↦ TopologyByExample.lindelofSpace_prod_of_compactSpace_left⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.LocallyArcConnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace Y] :
    TopologyByExample.LocallyArcConnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-arc-connected-indiscrete» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial X] :
    ((TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.LocallyArcConnectedSpace X) → (IndiscreteTopology Y) → (TopologyByExample.LocallyArcConnectedSpace (X × Y))) :=
  fun _ _ _ ↦ TopologyByExample.locallyArcConnectedSpace_arcConnected_prod_indiscrete

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (LocallyConnectedSpace (X × Y)) ↔ (LocallyConnectedSpace X) ∧ (LocallyConnectedSpace Y) :=
  TopologyByExample.locallyConnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-connected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace X] [LocallyConnectedSpace Y] :
    LocallyConnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (LocallyPathConnectedSpace (X × Y)) ↔ (LocallyPathConnectedSpace X) ∧ (LocallyPathConnectedSpace Y) :=
  TopologyByExample.locallyPathConnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-path-connected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y] :
    LocallyPathConnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-locally-path-connected-large-indiscrete» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((LocallyPathConnectedSpace X) → (IndiscreteTopology Y) → (Cardinal.mk Y < Cardinal.continuum) ∨ (TopologyByExample.LocallyArcConnectedSpace (X × Y))) :=
  fun _ _ ↦ by
  by_cases h : Cardinal.mk Y < Cardinal.continuum
  · exact Or.inl h
  · exact Or.inr (TopologyByExample.locallyArcConnectedSpace_prod_indiscrete_of_not_small h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologicalSpace.MetrizableSpace (X × Y)) ↔ (TopologicalSpace.MetrizableSpace X) ∧ (TopologicalSpace.MetrizableSpace Y) :=
  TopologyByExample.metrizableSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-metrizable.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y] :
    TopologicalSpace.MetrizableSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-noetherian» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologicalSpace.NoetherianSpace (X × Y)) ↔ (TopologicalSpace.NoetherianSpace X) ∧ (TopologicalSpace.NoetherianSpace Y) :=
  TopologyByExample.noetherianSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-noetherian.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] :
    TopologicalSpace.NoetherianSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-normal-compact-regular-second-countable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((NormalSpace X) → (TopologyByExample.CountablyParacompactSpace X) → (CompactSpace Y) → (RegularSpace Y) → (SecondCountableTopology Y) → (NormalSpace (X × Y))) ∧ ((CompactSpace X) → (RegularSpace X) → (SecondCountableTopology X) → (NormalSpace Y) → (TopologyByExample.CountablyParacompactSpace Y) → (NormalSpace (X × Y))) :=
  ⟨fun _ _ _ _ _ ↦ TopologyByExample.normalSpace_prod_of_countablyParacompactSpace, fun _ _ _ _ _ ↦ TopologyByExample.normalSpace_prod_of_compact_regular_secondCountable_left⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-normal-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((NormalSpace (X × Y)) → (NormalSpace X)) :=
  fun _ ↦ TopologyByExample.normalSpace_of_normalSpace_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-normal-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((NormalSpace (X × Y)) → (NormalSpace Y)) :=
  fun _ ↦ TopologyByExample.normalSpace_of_normalSpace_prod_right (X := X)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-paracompact-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((ParacompactSpace X) → (CompactSpace Y) → (ParacompactSpace (X × Y))) :=
  fun _ _ ↦ TopologyByExample.paracompactSpace_prod_of_compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-paracompact-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((ParacompactSpace (X × Y)) → (ParacompactSpace X)) :=
  TopologyByExample.paracompactSpace_of_paracompactSpace_prod_left

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-paracompact-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((ParacompactSpace (X × Y)) → (ParacompactSpace Y)) :=
  TopologyByExample.paracompactSpace_of_paracompactSpace_prod_right

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.PathPreconnectedSpace (X × Y)) ↔ (TopologyByExample.PathPreconnectedSpace X) ∧ (TopologyByExample.PathPreconnectedSpace Y) :=
  TopologyByExample.pathPreconnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-path-connected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.PathPreconnectedSpace Y] :
    TopologyByExample.PathPreconnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-path-connected-large-indiscrete» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.PathPreconnectedSpace X) → (IndiscreteTopology Y) → (Cardinal.mk Y < Cardinal.continuum) ∨ (TopologyByExample.ArcConnectedSpace (X × Y))) :=
  fun _ _ ↦ by
  by_cases h : Cardinal.mk Y < Cardinal.continuum
  · exact Or.inl h
  · exact Or.inr (TopologyByExample.arcConnectedSpace_prod_indiscrete_of_not_small h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-perfectly-normal-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.perfectlyNormalSpace_of_perfectlyNormalSpace_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-perfectly-normal-second-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace Y)) :=
  fun _ ↦ TopologyByExample.perfectlyNormalSpace_of_perfectlyNormalSpace_prod_right (X := X)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-pseudocompact-first-factor» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((TopologyByExample.PseudocompactSpace (X × Y)) → (TopologyByExample.PseudocompactSpace X)) :=
  fun _ ↦ TopologyByExample.pseudocompactSpace_of_prod_left (Y := Y)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (RegularSpace (X × Y)) ↔ (RegularSpace X) ∧ (RegularSpace Y) :=
  TopologyByExample.regularSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-regular.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y] :
    RegularSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-scattered» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.ScatteredSpace (X × Y)) ↔ (TopologyByExample.ScatteredSpace X) ∧ (TopologyByExample.ScatteredSpace Y) :=
  TopologyByExample.scatteredSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-scattered.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.ScatteredSpace X] [TopologyByExample.ScatteredSpace Y] :
    TopologyByExample.ScatteredSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-second-countable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-sigma-locally-finite-base» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.SigmaLocallyFiniteBase (X × Y)) ↔ (TopologyByExample.SigmaLocallyFiniteBase X) ∧ (TopologyByExample.SigmaLocallyFiniteBase Y) :=
  TopologyByExample.sigmaLocallyFiniteBase_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-sigma-locally-finite-base.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.SigmaLocallyFiniteBase X] [TopologyByExample.SigmaLocallyFiniteBase Y] :
    TopologyByExample.SigmaLocallyFiniteBase (X × Y) :=
  TopologyByExample.sigmaLocallyFiniteBase_prod

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-strongly-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.StronglyConnectedSpace (X × Y)) ↔ (TopologyByExample.StronglyConnectedSpace X) ∧ (TopologyByExample.StronglyConnectedSpace Y) :=
  TopologyByExample.stronglyConnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-strongly-connected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.StronglyConnectedSpace X] [TopologyByExample.StronglyConnectedSpace Y] :
    TopologyByExample.StronglyConnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t0» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (T0Space (X × Y)) ↔ (T0Space X) ∧ (T0Space Y) :=
  TopologyByExample.t0Space_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t0.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y] :
    T0Space (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t1» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (T1Space (X × Y)) ↔ (T1Space X) ∧ (T1Space Y) :=
  TopologyByExample.t1Space_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t1.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y] :
    T1Space (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t2» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (T2Space (X × Y)) ↔ (T2Space X) ∧ (T2Space Y) :=
  TopologyByExample.t2Space_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-t2.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] :
    T2Space (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TotallyDisconnectedSpace (X × Y)) ↔ (TotallyDisconnectedSpace X) ∧ (TotallyDisconnectedSpace Y) :=
  TopologyByExample.totallyDisconnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-disconnected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-path-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.TotallyPathDisconnectedSpace (X × Y)) ↔ (TopologyByExample.TotallyPathDisconnectedSpace X) ∧ (TopologyByExample.TotallyPathDisconnectedSpace Y) :=
  TopologyByExample.totallyPathDisconnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-path-disconnected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.TotallyPathDisconnectedSpace X] [TopologyByExample.TotallyPathDisconnectedSpace Y] :
    TopologyByExample.TotallyPathDisconnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-separated» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TotallySeparatedSpace (X × Y)) ↔ (TotallySeparatedSpace X) ∧ (TotallySeparatedSpace Y) :=
  TopologyByExample.totallySeparatedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-totally-separated.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TotallySeparatedSpace X] [TotallySeparatedSpace Y] :
    TotallySeparatedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-ultraconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (TopologyByExample.UltraconnectedSpace (X × Y)) ↔ (TopologyByExample.UltraconnectedSpace X) ∧ (TopologyByExample.UltraconnectedSpace Y) :=
  TopologyByExample.ultraconnectedSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-ultraconnected.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.UltraconnectedSpace Y] :
    TopologyByExample.UltraconnectedSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-ultraconnected-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.UltraconnectedSpace X) → (TopologyByExample.ArcConnectedSpace Y) → (TopologyByExample.TotallyPathDisconnectedSpace Y) ∨ (TopologyByExample.ArcConnectedSpace (X × Y))) :=
  fun _ _ ↦ by
  by_cases h : TopologyByExample.TotallyPathDisconnectedSpace Y
  · exact Or.inl h
  · exact Or.inr
      (TopologyByExample.arcConnectedSpace_ultraconnected_prod_of_not_totallyPathDisconnected h)

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-urysohn» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (T25Space (X × Y)) ↔ (T25Space X) ∧ (T25Space Y) :=
  TopologyByExample.t25Space_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-urysohn.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [T25Space X] [T25Space Y] :
    T25Space (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-weakly-locally-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (WeaklyLocallyCompactSpace (X × Y)) ↔ (WeaklyLocallyCompactSpace X) ∧ (WeaklyLocallyCompactSpace Y) :=
  TopologyByExample.weaklyLocallyCompactSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-weakly-locally-compact.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] [WeaklyLocallyCompactSpace Y] :
    WeaklyLocallyCompactSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-first-factor-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((DiscreteTopology X) → (CompletelyNormalSpace Y) → (CompletelyNormalSpace (X × Y))) ∧ ((DiscreteTopology X) → (CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_discreteTopology_left.2, fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_discreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-first-factor-countably-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((DiscreteTopology X) → (TopologyByExample.CountablyParacompactSpace Y) → (TopologyByExample.CountablyParacompactSpace (X × Y))) ∧ ((DiscreteTopology X) → (TopologyByExample.CountablyParacompactSpace (X × Y)) → (TopologyByExample.CountablyParacompactSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_discreteTopology_left.2, fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_discreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-first-factor-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((DiscreteTopology X) → (NormalSpace Y) → (NormalSpace (X × Y))) ∧ ((DiscreteTopology X) → (NormalSpace (X × Y)) → (NormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_discreteTopology_left.2, fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_discreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-first-factor-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    ((DiscreteTopology X) → (PerfectlyNormalSpace Y) → (PerfectlyNormalSpace (X × Y))) ∧ ((DiscreteTopology X) → (PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_discreteTopology_left.2, fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_discreteTopology_left.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-second-factor-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology Y) → (CompletelyNormalSpace X) → (CompletelyNormalSpace (X × Y))) ∧ ((DiscreteTopology Y) → (CompletelyNormalSpace (X × Y)) → (CompletelyNormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_discreteTopology_right.2, fun _ ↦ TopologyByExample.completelyNormalSpace_prod_iff_of_discreteTopology_right.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-second-factor-countably-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology Y) → (TopologyByExample.CountablyParacompactSpace X) → (TopologyByExample.CountablyParacompactSpace (X × Y))) ∧ ((DiscreteTopology Y) → (TopologyByExample.CountablyParacompactSpace (X × Y)) → (TopologyByExample.CountablyParacompactSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_discreteTopology_right.2, fun _ ↦ TopologyByExample.countablyParacompactSpace_prod_iff_of_discreteTopology_right.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-second-factor-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology Y) → (NormalSpace X) → (NormalSpace (X × Y))) ∧ ((DiscreteTopology Y) → (NormalSpace (X × Y)) → (NormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_discreteTopology_right.2, fun _ ↦ TopologyByExample.normalSpace_prod_iff_of_discreteTopology_right.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-second-factor-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology Y) → (ParacompactSpace X) → (ParacompactSpace (X × Y))) ∧ ((DiscreteTopology Y) → (ParacompactSpace (X × Y)) → (ParacompactSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.paracompactSpace_prod_iff_of_discreteTopology_right.2, fun _ ↦ TopologyByExample.paracompactSpace_prod_iff_of_discreteTopology_right.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-with-discrete-second-factor-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] :
    ((DiscreteTopology Y) → (PerfectlyNormalSpace X) → (PerfectlyNormalSpace (X × Y))) ∧ ((DiscreteTopology Y) → (PerfectlyNormalSpace (X × Y)) → (PerfectlyNormalSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_discreteTopology_right.2, fun _ ↦ TopologyByExample.perfectlyNormalSpace_prod_iff_of_discreteTopology_right.1⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-zero-dimensional» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    (ZeroDimensionalSpace (X × Y)) ↔ (ZeroDimensionalSpace X) ∧ (ZeroDimensionalSpace Y) :=
  TopologyByExample.zeroDimensionalSpace_prod_iff
-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.product-zero-dimensional.forward» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] :
    ZeroDimensionalSpace (X × Y) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.pseudocompact-countably-paracompact-countably-compact» (X : Type _) [TopologicalSpace X] [CompletelyRegularSpace X] [TopologyByExample.PseudocompactSpace X] [TopologyByExample.CountablyParacompactSpace X] :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_pseudocompact_of_countablyParacompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.punctiform-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.PunctiformSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  TopologyByExample.PolishSpaces.punctiform_totallyPathDisconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.r0-t0-implies-t1» (X : Type _) [TopologicalSpace X] [R0Space X] [T0Space X] :
    T1Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.realcompact-implies-completely-regular» (X : Type _) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X] :
    CompletelyRegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.realcompact-implies-hausdorff» (X : Type _) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X] :
    T2Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.realcompact-pseudocompact-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.RealcompactSpace X] [TopologyByExample.PseudocompactSpace X] :
    CompactSpace X :=
  TopologyByExample.RealcompactSpace.compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-hereditarily-lindelof-implies-perfectly-normal» (X : Type _) [TopologicalSpace X] [RegularSpace X] [HereditarilyLindelofSpace X] :
    PerfectlyNormalSpace X :=
  TopologyByExample.perfectlyNormalSpace_of_regularSpace_of_hereditarilyLindelofSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-implies-r0» (X : Type _) [TopologicalSpace X] [RegularSpace X] :
    R0Space X :=
  TopologyByExample.r0Space_of_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-implies-semiregular» (X : Type _) [TopologicalSpace X] [RegularSpace X] :
    TopologyByExample.SemiregularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-lindelof-implies-normal» (X : Type _) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] :
    NormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-lindelof-implies-paracompact» (X : Type _) [TopologicalSpace X] [RegularSpace X] [LindelofSpace X] :
    ParacompactSpace X :=
  TopologyByExample.paracompactSpace_of_regularSpace_of_lindelofSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-path-connected-locally-arc-connected-implies-arc-connected» (X : Type _) [TopologicalSpace X] [RegularSpace X] [TopologyByExample.PathPreconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_regular_pathPreconnected_locallyArcConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-sigma-locally-finite-base-implies-countably-paracompact» (X : Type _) [TopologicalSpace X] [RegularSpace X] [TopologyByExample.SigmaLocallyFiniteBase X] :
    TopologyByExample.CountablyParacompactSpace X :=
  TopologyByExample.countablyParacompactSpace_of_regularSpace_of_sigmaLocallyFiniteBase

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-sigma-locally-finite-base-implies-normal» (X : Type _) [TopologicalSpace X] [RegularSpace X] [TopologyByExample.SigmaLocallyFiniteBase X] :
    NormalSpace X :=
  TopologyByExample.normalSpace_of_sigmaLocallyFiniteBase

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-t0-sigma-locally-finite-base-implies-metrizable» (X : Type _) [TopologicalSpace X] [RegularSpace X] [T0Space X] [TopologyByExample.SigmaLocallyFiniteBase X] :
    TopologicalSpace.MetrizableSpace X :=
  TopologyByExample.metrizableSpace_of_sigmaLocallyFiniteBase

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-t2-second-countable-implies-metrizable» (X : Type _) [TopologicalSpace X] [RegularSpace X] [T2Space X] [SecondCountableTopology X] :
    TopologicalSpace.MetrizableSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-weakly-locally-compact-implies-baire» (X : Type _) [TopologicalSpace X] [RegularSpace X] [WeaklyLocallyCompactSpace X] :
    BaireSpace X :=
  TopologyByExample.baireSpace_of_regularSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-weakly-locally-compact-implies-completely-regular» (X : Type _) [TopologicalSpace X] [RegularSpace X] [WeaklyLocallyCompactSpace X] :
    CompletelyRegularSpace X :=
  TopologyByExample.completelyRegularSpace_of_regularSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.regular-weakly-locally-compact-implies-locally-compact» (X : Type _) [TopologicalSpace X] [RegularSpace X] [WeaklyLocallyCompactSpace X] :
    LocallyCompactSpace X :=
  TopologyByExample.locallyCompactSpace_of_regularSpace_of_weaklyLocallyCompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.rigid-implies-t0» (X : Type _) [TopologicalSpace X] [TopologyByExample.RigidSpace X] :
    T0Space X :=
  TopologyByExample.rigid_t0Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.rigid-not-hfpp-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.RigidSpace X] (h2 : ¬(TopologyByExample.HomeomorphismFixedPointProperty X)) :
    Subsingleton X :=
  TopologyByExample.HomeoGroups.rigid_not_hfpp_subsingleton h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-implies-baire» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] :
    BaireSpace X :=
  TopologyByExample.baireSpace_of_scatteredSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-implies-t0» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] :
    T0Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-metrizable-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] [TopologicalSpace.MetrizableSpace X] :
    ZeroDimensionalSpace X :=
  TopologyByExample.zeroDimensionalSpace_of_scatteredSpace_of_metrizableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-no-isolated-implies-not-dispersion-point» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2 : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.HasDispersionPoint X) :=
  TopologyByExample.PolishSpaces.scattered_no_isolated_not_hasDispersionPoint h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-no-isolated-implies-not-group» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2 : ¬(TopologyByExample.HasIsolatedPoint X)) :
    ¬(TopologyByExample.AdmitsTopologicalGroupStructure X) :=
  TopologyByExample.PolishSpaces.scattered_no_isolated_not_admitsTopologicalGroupStructure h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-no-isolated-point-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] (h2 : ¬(TopologyByExample.HasIsolatedPoint X)) :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_scatteredSpace_of_not_hasIsolatedPoint h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-second-countable-implies-countable» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] [TopologyByExample.ScatteredSpace X] :
    Countable X :=
  TopologyByExample.PolishSpaces.scattered_secondCountable_countable

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-second-countable-implies-sigma-compact» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] [TopologyByExample.ScatteredSpace X] :
    SigmaCompactSpace X :=
  TopologyByExample.PolishSpaces.scattered_secondCountable_sigmaCompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-t1-implies-totally-disconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] [T1Space X] :
    TotallyDisconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.scattered-t1-rigid-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.ScatteredSpace X] [T1Space X] [TopologyByExample.RigidSpace X] :
    Subsingleton X :=
  TopologyByExample.PolishSpaces.scattered_t1_rigid_subsingleton

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.second-countable-implies-first-countable» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    FirstCountableTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.second-countable-implies-hereditarily-lindelof» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    HereditarilyLindelofSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.second-countable-implies-lindelof» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    LindelofSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.second-countable-implies-separable» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologicalSpace.SeparableSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.second-countable-implies-sigma-locally-finite-base» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    TopologyByExample.SigmaLocallyFiniteBase X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.separable-implies-countable-chain-condition» (X : Type _) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable :=
  TopologyByExample.countableChainCondition_of_separableSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.separable-metacompact-implies-lindelof» (X : Type _) [TopologicalSpace X] [TopologicalSpace.SeparableSpace X] [TopologyByExample.MetacompactSpace X] :
    LindelofSpace X :=
  TopologyByExample.lindelofSpace_of_separableSpace_of_metacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.separable-metrizable-implies-second-countable» (X : Type _) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.SeparableSpace X] :
    SecondCountableTopology X :=
  letI := TopologicalSpace.pseudoMetrizableSpaceUniformity X; haveI := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X; UniformSpace.secondCountable_of_separable X

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sequential-sequentially-discrete-implies-discrete» (X : Type _) [TopologicalSpace X] [SequentialSpace X] [TopologyByExample.SequentiallyDiscreteSpace X] :
    DiscreteTopology X :=
  TopologyByExample.discreteTopology_of_sequentialSpace_of_sequentiallyDiscreteSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sequentially-compact-implies-countably-compact» (X : Type _) [TopologicalSpace X] [SeqCompactSpace X] :
    CountablyCompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sequentially-compact-infinite-implies-has-nontrivial-convergent-sequence» (X : Type _) [TopologicalSpace X] [SeqCompactSpace X] (h2 : ¬(Finite X)) :
    TopologyByExample.HasNontrivialConvergentSequence X :=
  TopologyByExample.CompactHausdorff.seqCompact_infinite_hasNontrivialConvergentSequence h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sequentially-discrete-frechet-urysohn-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.SequentiallyDiscreteSpace X] [FrechetUrysohnSpace X] :
    DiscreteTopology X :=
  TopologyByExample.SequentiallyDiscreteSpace.discreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sequentially-discrete-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [TopologyByExample.SequentiallyDiscreteSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  TopologyByExample.SequentiallyDiscreteSpace.totallyPathDisconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sigma-compact-implies-lindelof» (X : Type _) [TopologicalSpace X] [SigmaCompactSpace X] :
    LindelofSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sigma-compact-t2-implies-metacompact» (X : Type _) [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X] :
    TopologyByExample.MetacompactSpace X :=
  TopologyByExample.metacompactSpace_of_sigmaCompactSpace_of_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sigma-compact-t2-normal-biconnected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X] [NormalSpace X] [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_sigmaCompactSpace_of_t2Space_of_normalSpace_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sigma-locally-compact-implies-sigma-compact» (X : Type _) [TopologicalSpace X] (h1 : SigmaCompactSpace X ∧ WeaklyLocallyCompactSpace X) :
    SigmaCompactSpace X :=
  TopologyByExample.sigmaCompactSpace_of_sigmaLocallyCompact h1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sober-implies-t0» (X : Type _) [TopologicalSpace X] [TopologyByExample.SoberSpace X] :
    T0Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-2-homogeneous-not-connected-implies-totally-separated» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyTwoHomogeneousSpace X] (h2 : ¬(PreconnectedSpace X)) :
    TotallySeparatedSpace X :=
  TopologyByExample.HomeoGroups.stronglyTwoHomogeneous_not_connected_totallySeparated h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-connected-completely-regular-implies-indiscrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyConnectedSpace X] [CompletelyRegularSpace X] :
    IndiscreteTopology X :=
  TopologyByExample.indiscreteTopology_of_stronglyConnectedSpace_of_completelyRegularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-connected-functionally-hausdorff-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyConnectedSpace X] [TopologyByExample.FunctionallyHausdorffSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_stronglyConnectedSpace_of_functionallyHausdorffSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-connected-implies-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyConnectedSpace X] :
    PreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-connected-implies-f-space» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.FSpace X :=
  TopologyByExample.stronglyConnected_fSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.strongly-connected-implies-pseudocompact» (X : Type _) [TopologicalSpace X] [TopologyByExample.StronglyConnectedSpace X] :
    TopologyByExample.PseudocompactSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.submetrizable-implies-functionally-hausdorff» (X : Type _) [TopologicalSpace X] [TopologyByExample.SubmetrizableSpace X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
  TopologyByExample.SubmetrizableSpace.functionallyHausdorffSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-abelian-homeomorphism-group» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.AbelianHomeomorphismGroup X :=
  TopologyByExample.HomeoGroups.subsingleton_abelianHomeomorphismGroup

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-arc-connected» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.ArcConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-biconnected» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.BiconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-compact-open-homeo-group» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.CompactOpenHomeoGroup X :=
  TopologyByExample.HomeoGroups.subsingleton_compactOpenHomeoGroup

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-discrete» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    DiscreteTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-finite» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    Finite X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-finitely-many-orbits» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.FinitelyManyOrbitsSpace X :=
  TopologyByExample.HomeoGroups.subsingleton_finitelyManyOrbitsSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-indiscrete» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    IndiscreteTopology X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.subsingleton-implies-torsion-homeomorphism-group» (X : Type _) [TopologicalSpace X] [Subsingleton X] :
    TopologyByExample.TorsionHomeomorphismGroup X :=
  TopologyByExample.HomeoGroups.subsingleton_torsionHomeomorphismGroup

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (CompactSpace (X ⊕ Y)) ↔ (CompactSpace X) ∧ (CompactSpace Y) :=
  TopologyByExample.compactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-completely-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologicalSpace.IsCompletelyMetrizableSpace (X ⊕ Y)) ↔ (TopologicalSpace.IsCompletelyMetrizableSpace X) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace Y) :=
  TopologyByExample.isCompletelyMetrizableSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (CompletelyNormalSpace (X ⊕ Y)) ↔ (CompletelyNormalSpace X) ∧ (CompletelyNormalSpace Y) :=
  TopologyByExample.completelyNormalSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-completely-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (CompletelyRegularSpace (X ⊕ Y)) ↔ (CompletelyRegularSpace X) ∧ (CompletelyRegularSpace Y) :=
  TopologyByExample.completelyRegularSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-countable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (Countable (X ⊕ Y)) ↔ (Countable X) ∧ (Countable Y) :=
  TopologyByExample.countable_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-countably-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (CountablyCompactSpace (X ⊕ Y)) ↔ (CountablyCompactSpace X) ∧ (CountablyCompactSpace Y) :=
  TopologyByExample.countablyCompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-countably-metacompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.CountablyMetacompactSpace (X ⊕ Y)) ↔ (TopologyByExample.CountablyMetacompactSpace X) ∧ (TopologyByExample.CountablyMetacompactSpace Y) :=
  TopologyByExample.countablyMetacompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-countably-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.CountablyParacompactSpace (X ⊕ Y)) ↔ (TopologyByExample.CountablyParacompactSpace X) ∧ (TopologyByExample.CountablyParacompactSpace Y) :=
  TopologyByExample.countablyParacompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-discrete» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (DiscreteTopology (X ⊕ Y)) ↔ (DiscreteTopology X) ∧ (DiscreteTopology Y) :=
  TopologyByExample.discreteTopology_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-extremally-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (ExtremallyDisconnected (X ⊕ Y)) ↔ (ExtremallyDisconnected X) ∧ (ExtremallyDisconnected Y) :=
  TopologyByExample.extremallyDisconnected_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-finite» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (Finite (X ⊕ Y)) ↔ (Finite X) ∧ (Finite Y) :=
  TopologyByExample.CompactHausdorff.sum_finite_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-functionally-hausdorff» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.FunctionallyHausdorffSpace (X ⊕ Y)) ↔ (TopologyByExample.FunctionallyHausdorffSpace X) ∧ (TopologyByExample.FunctionallyHausdorffSpace Y) :=
  TopologyByExample.functionallyHausdorffSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-has-closed-point» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint (X ⊕ Y))) ∧ ((TopologyByExample.HasClosedPoint Y) → (TopologyByExample.HasClosedPoint (X ⊕ Y))) :=
  ⟨fun h ↦ by let := h; exact TopologyByExample.hasClosedPoint_sum_left, fun h ↦ by let := h; exact TopologyByExample.hasClosedPoint_sum_right⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-has-countable-dispersion-set» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.HasCountableDispersionSet (X ⊕ Y)) ↔ (TopologyByExample.HasCountableDispersionSet X) ∧ (TopologyByExample.HasCountableDispersionSet Y) :=
  TopologyByExample.PolishSpaces.sum_hasCountableDispersionSet_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-hyperconnected-summands» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((PreirreducibleSpace (X ⊕ Y)) → (PreirreducibleSpace X)) ∧ ((PreirreducibleSpace (X ⊕ Y)) → (PreirreducibleSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.preirreducibleSpace_of_sum_left (Y := Y), fun _ ↦ TopologyByExample.preirreducibleSpace_of_sum_right (X := X)⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-locally-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.LocallyArcConnectedSpace (X ⊕ Y)) ↔ (TopologyByExample.LocallyArcConnectedSpace X) ∧ (TopologyByExample.LocallyArcConnectedSpace Y) :=
  TopologyByExample.locallyArcConnectedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-locally-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (LocallyConnectedSpace (X ⊕ Y)) ↔ (LocallyConnectedSpace X) ∧ (LocallyConnectedSpace Y) :=
  TopologyByExample.locallyConnectedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-locally-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (LocallyPathConnectedSpace (X ⊕ Y)) ↔ (LocallyPathConnectedSpace X) ∧ (LocallyPathConnectedSpace Y) :=
  TopologyByExample.locallyPathConnectedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologicalSpace.MetrizableSpace (X ⊕ Y)) ↔ (TopologicalSpace.MetrizableSpace X) ∧ (TopologicalSpace.MetrizableSpace Y) :=
  TopologyByExample.metrizableSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (NormalSpace (X ⊕ Y)) ↔ (NormalSpace X) ∧ (NormalSpace Y) :=
  TopologyByExample.normalSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-not-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((PreconnectedSpace (X ⊕ Y)) → False) :=
  TopologyByExample.not_preconnectedSpace_sum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-not-hyperconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((PreirreducibleSpace (X ⊕ Y)) → False) :=
  TopologyByExample.not_preirreducibleSpace_sum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-not-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((TopologyByExample.PathPreconnectedSpace (X ⊕ Y)) → False) :=
  TopologyByExample.not_pathPreconnectedSpace_sum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-not-strongly-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((TopologyByExample.StronglyConnectedSpace (X ⊕ Y)) → False) :=
  TopologyByExample.not_stronglyConnectedSpace_sum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-not-ultraconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y] :
    ((TopologyByExample.UltraconnectedSpace (X ⊕ Y)) → False) :=
  TopologyByExample.not_ultraconnectedSpace_sum

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (ParacompactSpace (X ⊕ Y)) ↔ (ParacompactSpace X) ∧ (ParacompactSpace Y) :=
  TopologyByExample.paracompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (PerfectlyNormalSpace (X ⊕ Y)) ↔ (PerfectlyNormalSpace X) ∧ (PerfectlyNormalSpace Y) :=
  TopologyByExample.perfectlyNormalSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-pseudocompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.PseudocompactSpace (X ⊕ Y)) ↔ (TopologyByExample.PseudocompactSpace X) ∧ (TopologyByExample.PseudocompactSpace Y) :=
  TopologyByExample.pseudocompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (RegularSpace (X ⊕ Y)) ↔ (RegularSpace X) ∧ (RegularSpace Y) :=
  TopologyByExample.regularSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-scattered» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.ScatteredSpace (X ⊕ Y)) ↔ (TopologyByExample.ScatteredSpace X) ∧ (TopologyByExample.ScatteredSpace Y) :=
  TopologyByExample.scatteredSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-strongly-connected-summands» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.StronglyConnectedSpace (X ⊕ Y)) → (TopologyByExample.StronglyConnectedSpace X)) ∧ ((TopologyByExample.StronglyConnectedSpace (X ⊕ Y)) → (TopologyByExample.StronglyConnectedSpace Y)) :=
  ⟨fun _ ↦ TopologyByExample.stronglyConnectedSpace_of_sum_left (Y := Y), fun _ ↦ TopologyByExample.stronglyConnectedSpace_of_sum_right (X := X)⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-t0» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (T0Space (X ⊕ Y)) ↔ (T0Space X) ∧ (T0Space Y) :=
  TopologyByExample.t0Space_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-t1» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (T1Space (X ⊕ Y)) ↔ (T1Space X) ∧ (T1Space Y) :=
  TopologyByExample.t1Space_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-t2» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (T2Space (X ⊕ Y)) ↔ (T2Space X) ∧ (T2Space Y) :=
  TopologyByExample.t2Space_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-totally-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TotallyDisconnectedSpace (X ⊕ Y)) ↔ (TotallyDisconnectedSpace X) ∧ (TotallyDisconnectedSpace Y) :=
  TopologyByExample.totallyDisconnectedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-totally-path-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TopologyByExample.TotallyPathDisconnectedSpace (X ⊕ Y)) ↔ (TopologyByExample.TotallyPathDisconnectedSpace X) ∧ (TopologyByExample.TotallyPathDisconnectedSpace Y) :=
  TopologyByExample.totallyPathDisconnectedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-totally-separated» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (TotallySeparatedSpace (X ⊕ Y)) ↔ (TotallySeparatedSpace X) ∧ (TotallySeparatedSpace Y) :=
  TopologyByExample.totallySeparatedSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-urysohn» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (T25Space (X ⊕ Y)) ↔ (T25Space X) ∧ (T25Space Y) :=
  TopologyByExample.t25Space_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-weakly-locally-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (WeaklyLocallyCompactSpace (X ⊕ Y)) ↔ (WeaklyLocallyCompactSpace X) ∧ (WeaklyLocallyCompactSpace Y) :=
  TopologyByExample.weaklyLocallyCompactSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.sum-zero-dimensional» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    (ZeroDimensionalSpace (X ⊕ Y)) ↔ (ZeroDimensionalSpace X) ∧ (ZeroDimensionalSpace Y) :=
  TopologyByExample.zeroDimensionalSpace_sum_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t0-admits-group-implies-t2» (X : Type _) [TopologicalSpace X] [T0Space X] [TopologyByExample.AdmitsTopologicalGroupStructure X] :
    T2Space X :=
  TopologyByExample.HomeoGroups.t0_admitsGroup_t2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-completely-normal» (X : Type _) [TopologicalSpace X] [T0Space X] [NormalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    CompletelyNormalSpace X :=
  TopologyByExample.completelyNormalSpace_of_t0_normal_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-countably-metacompact» (X : Type _) [TopologicalSpace X] [T0Space X] [NormalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.CountablyMetacompactSpace X :=
  TopologyByExample.countablyMetacompactSpace_of_t0_normal_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t0-normal-dispersion-point-locally-connected-implies-scattered» (X : Type _) [TopologicalSpace X] [T0Space X] [NormalSpace X] [TopologyByExample.HasDispersionPoint X] [LocallyConnectedSpace X] :
    TopologyByExample.ScatteredSpace X :=
  TopologyByExample.scatteredSpace_of_t0_normal_hasDispersionPoint_locallyConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t0-regular-implies-urysohn» (X : Type _) [TopologicalSpace X] [T0Space X] [RegularSpace X] :
    T25Space X :=
  TopologyByExample.t25Space_of_t0Space_of_regularSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-biconnected-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [T1Space X] [TopologyByExample.BiconnectedSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  TopologyByExample.totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-dispersion-point-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [T1Space X] [TopologyByExample.HasDispersionPoint X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  TopologyByExample.totallyPathDisconnectedSpace_of_t1Space_of_hasDispersionPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-implies-r0» (X : Type _) [TopologicalSpace X] [T1Space X] :
    R0Space X :=
  TopologyByExample.r0Space_of_t1Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-implies-t0» (X : Type _) [TopologicalSpace X] [T1Space X] :
    T0Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-limit-point-compact-implies-countably-compact» (X : Type _) [TopologicalSpace X] [T1Space X] (h2 : ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_limitPointCompact h2

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-locally-connected-biconnected-implies-hyperconnected» (X : Type _) [TopologicalSpace X] [T1Space X] [LocallyConnectedSpace X] [TopologyByExample.BiconnectedSpace X] :
    PreirreducibleSpace X :=
  TopologyByExample.preirreducibleSpace_of_t1Space_of_locallyConnectedSpace_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-nonempty-implies-has-closed-point» (X : Type _) [TopologicalSpace X] [T1Space X] [Nonempty X] :
    TopologyByExample.HasClosedPoint X :=
  TopologyByExample.hasClosedPoint_of_t1Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t1-well-filtered-coherent-locally-compact-implies-t2» (X : Type _) [TopologicalSpace X] [T1Space X] [TopologyByExample.WellFilteredSpace X] [TopologyByExample.CoherentSpace X] [LocallyCompactSpace X] :
    T2Space X :=
  TopologyByExample.t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t2-implies-kc» (X : Type _) [TopologicalSpace X] [T2Space X] :
    TopologyByExample.KCSpace X :=
  TopologyByExample.kcSpace_of_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t2-implies-sober» (X : Type _) [TopologicalSpace X] [T2Space X] :
    TopologyByExample.SoberSpace X :=
  TopologyByExample.soberSpace_of_t2Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t2-implies-t1» (X : Type _) [TopologicalSpace X] [T2Space X] :
    T1Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t2-totally-disconnected-weakly-locally-compact-implies-zero-dimensional» (X : Type _) [TopologicalSpace X] [T2Space X] [TotallyDisconnectedSpace X] [WeaklyLocallyCompactSpace X] :
    ZeroDimensionalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.t2-weakly-locally-compact-implies-regular» (X : Type _) [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X] :
    RegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-disconnected-implies-countable-dispersion-set» (X : Type _) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.HasCountableDispersionSet X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-disconnected-implies-punctiform» (X : Type _) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.PunctiformSpace X :=
  TopologyByExample.PolishSpaces.totallyDisconnected_punctiform

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-disconnected-implies-t1» (X : Type _) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    T1Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-disconnected-implies-totally-path-disconnected» (X : Type _) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    TopologyByExample.TotallyPathDisconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-path-disconnected-implies-t1» (X : Type _) [TopologicalSpace X] [TopologyByExample.TotallyPathDisconnectedSpace X] :
    T1Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-path-disconnected-locally-path-connected-implies-discrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.TotallyPathDisconnectedSpace X] [LocallyPathConnectedSpace X] :
    DiscreteTopology X :=
  TopologyByExample.TotallyPathDisconnectedSpace.discreteTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-path-disconnected-path-connected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [TopologyByExample.TotallyPathDisconnectedSpace X] [TopologyByExample.PathPreconnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.TotallyPathDisconnectedSpace.subsingleton

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-separated-implies-functionally-hausdorff» (X : Type _) [TopologicalSpace X] [TotallySeparatedSpace X] :
    TopologyByExample.FunctionallyHausdorffSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-separated-implies-t2» (X : Type _) [TopologicalSpace X] [TotallySeparatedSpace X] :
    T2Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-separated-implies-totally-disconnected» (X : Type _) [TopologicalSpace X] [TotallySeparatedSpace X] :
    TotallyDisconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.totally-separated-implies-urysohn» (X : Type _) [TopologicalSpace X] [TotallySeparatedSpace X] :
    T25Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-completely-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    CompletelyNormalSpace X :=
  TopologyByExample.completelyNormalSpace_of_ultraconnected_biconnected_not_dispersion h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-biconnected-not-dispersion-implies-finite» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.BiconnectedSpace X] (h3 : ¬(TopologyByExample.HasDispersionPoint X)) :
    Finite X :=
  TopologyByExample.finite_of_ultraconnected_biconnected_not_dispersion h3

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-countably-metacompact-implies-countably-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.CountablyMetacompactSpace X] :
    CountablyCompactSpace X :=
  TopologyByExample.countablyCompactSpace_of_ultraconnectedSpace_of_countablyMetacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-dispersion-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.HasDispersionPoint X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_ultraconnectedSpace_of_hasDispersionPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-has-closed-point-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.HasClosedPoint X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_ultraconnectedSpace_of_hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-implies-limit-point-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] :
    ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s) :=
  TopologyByExample.limitPointCompact_of_ultraconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-implies-normal» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] :
    NormalSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-implies-path-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] :
    TopologyByExample.PathPreconnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-implies-strongly-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] :
    TopologyByExample.StronglyConnectedSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-locally-arc-connected-implies-arc-connected» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.LocallyArcConnectedSpace X] :
    TopologyByExample.ArcConnectedSpace X :=
  TopologyByExample.arcConnectedSpace_of_ultraconnected_locallyArcConnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-metacompact-implies-compact» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [TopologyByExample.MetacompactSpace X] :
    CompactSpace X :=
  TopologyByExample.compactSpace_of_ultraconnectedSpace_of_metacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.ultraconnected-r0-implies-indiscrete» (X : Type _) [TopologicalSpace X] [TopologyByExample.UltraconnectedSpace X] [R0Space X] :
    IndiscreteTopology X :=
  TopologyByExample.indiscreteTopology_of_ultraconnectedSpace_of_r0Space

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-arc-connected-unconditional» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone X))) :=
  TopologyByExample.UniformCone.arcConnectedSpace_any

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-compact» (X : Type _) [TopologicalSpace X] [Nonempty X] [CompactSpace X] :
    CompactSpace (TopologyByExample.UniformCone X) :=
  TopologyByExample.UniformCone.compactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-compact-reflection» (X : Type _) [TopologicalSpace X] :
    ((CompactSpace (TopologyByExample.UniformCone X)) → (CompactSpace X)) :=
  fun h ↦ TopologyByExample.UniformCone.compactSpace_iff.mp h

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-completely-metrizable-reflection» (X : Type _) [TopologicalSpace X] :
    ((TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone X)) → (TopologicalSpace.IsCompletelyMetrizableSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.UniformCone.isCompletelyMetrizableSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-completely-normal-reflection» (X : Type _) [TopologicalSpace X] :
    ((CompletelyNormalSpace (TopologyByExample.UniformCone X)) → (CompletelyNormalSpace X)) :=
  fun _ ↦ TopologyByExample.UniformCone.completelyNormalSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-completely-regular» (X : Type _) [TopologicalSpace X] :
    ((CompletelyRegularSpace X) → (CompletelyRegularSpace (TopologyByExample.UniformCone X))) ∧ ((CompletelyRegularSpace (TopologyByExample.UniformCone X)) → (CompletelyRegularSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.completelyRegularSpace, fun _ ↦ TopologyByExample.UniformCone.completelyRegularSpace_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-countable-chain-condition» (X : Type _) [TopologicalSpace X] :
    (∀ S : Set (Set (TopologyByExample.UniformCone X)), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) ↔ (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable) :=
  TopologyByExample.CompactHausdorff.uniformCone_ccc_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-countably-compact» (X : Type _) [TopologicalSpace X] :
    (CountablyCompactSpace (TopologyByExample.UniformCone X)) ↔ (CountablyCompactSpace X) :=
  TopologyByExample.UniformCone.countablyCompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-countably-metacompact» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.CountablyMetacompactSpace X) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone X))) ∧ ((TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone X)) → (TopologyByExample.CountablyMetacompactSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.countablyMetacompactSpace, fun _ ↦ TopologyByExample.UniformCone.countablyMetacompactSpace_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-first-countable» (X : Type _) [TopologicalSpace X] :
    (FirstCountableTopology (TopologyByExample.UniformCone X)) ↔ (FirstCountableTopology X) :=
  TopologyByExample.UniformCone.firstCountableTopology_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-functionally-hausdorff» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.FunctionallyHausdorffSpace X) → (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone X))) ∧ ((TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone X)) → (TopologyByExample.FunctionallyHausdorffSpace X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.functionallyHausdorffSpace, fun _ ↦ TopologyByExample.UniformCone.functionallyHausdorffSpace_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-has-closed-point» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.UniformCone X))) :=
  TopologyByExample.hasClosedPoint_uniformCone

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-locally-arc-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.LocallyArcConnectedSpace X) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone X))) :=
  fun _ ↦ TopologyByExample.UniformCone.locallyArcConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-locally-connected» (X : Type _) [TopologicalSpace X] [LocallyConnectedSpace X] :
    LocallyConnectedSpace (TopologyByExample.UniformCone X) :=
  TopologyByExample.UniformCone.locallyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-locally-connected-reflection» (X : Type _) [TopologicalSpace X] :
    ((LocallyConnectedSpace (TopologyByExample.UniformCone X)) → (LocallyConnectedSpace X)) :=
  fun _ ↦ TopologyByExample.UniformCone.locallyConnectedSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-locally-path-connected» (X : Type _) [TopologicalSpace X] :
    ((LocallyPathConnectedSpace X) → (LocallyPathConnectedSpace (TopologyByExample.UniformCone X))) :=
  fun _ ↦ TopologyByExample.UniformCone.locallyPathConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-locally-path-connected-reflection» (X : Type _) [TopologicalSpace X] :
    ((LocallyPathConnectedSpace (TopologyByExample.UniformCone X)) → (LocallyPathConnectedSpace X)) :=
  fun h ↦ by let := h; exact TopologyByExample.UniformCone.locallyPathConnectedSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-metrizable-reflection» (X : Type _) [TopologicalSpace X] :
    ((TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone X)) → (TopologicalSpace.MetrizableSpace X)) :=
  fun _ ↦ TopologyByExample.UniformCone.metrizableSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-normal-countably-paracompact» (X : Type _) [TopologicalSpace X] :
    ((NormalSpace X) → (TopologyByExample.CountablyParacompactSpace X) → (NormalSpace (TopologyByExample.UniformCone X))) :=
  fun _ _ ↦ TopologyByExample.UniformCone.normalSpace_of_countablyParacompactSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-normal-reflection» (X : Type _) [TopologicalSpace X] :
    ((NormalSpace (TopologyByExample.UniformCone X)) → (NormalSpace X)) :=
  fun _ ↦ TopologyByExample.UniformCone.normalSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-not-biconnected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone X)) → False) :=
  TopologyByExample.UniformCone.not_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-not-scattered» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone X)) → False) :=
  TopologyByExample.CompactHausdorff.uniformCone_not_scattered

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-not-strongly-connected» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone X)) → False) :=
  TopologyByExample.UniformCone.not_stronglyConnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-not-zero-dimensional» (X : Type _) [TopologicalSpace X] [Nonempty X] :
    ((ZeroDimensionalSpace (TopologyByExample.UniformCone X)) → False) :=
  TopologyByExample.CompactHausdorff.uniformCone_not_zeroDimensional

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-paracompact» (X : Type _) [TopologicalSpace X] :
    (ParacompactSpace (TopologyByExample.UniformCone X)) ↔ (ParacompactSpace X) :=
  TopologyByExample.UniformCone.paracompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-path-connected» (X : Type _) [TopologicalSpace X] :
    ((TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone X))) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-perfectly-normal» (X : Type _) [TopologicalSpace X] :
    (PerfectlyNormalSpace (TopologyByExample.UniformCone X)) ↔ (PerfectlyNormalSpace X) :=
  TopologyByExample.UniformCone.perfectlyNormalSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-regular» (X : Type _) [TopologicalSpace X] [RegularSpace X] :
    RegularSpace (TopologyByExample.UniformCone X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-regular-reflection» (X : Type _) [TopologicalSpace X] :
    ((RegularSpace (TopologyByExample.UniformCone X)) → (RegularSpace X)) :=
  fun _ ↦ TopologyByExample.UniformCone.regularSpace_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-second-countable» (X : Type _) [TopologicalSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (TopologyByExample.UniformCone X) :=
  TopologyByExample.UniformCone.secondCountableTopology

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-second-countable-reflection» (X : Type _) [TopologicalSpace X] :
    ((SecondCountableTopology (TopologyByExample.UniformCone X)) → (SecondCountableTopology X)) :=
  fun _ ↦ TopologyByExample.UniformCone.secondCountableTopology_of_uniformCone

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-sigma-compact» (X : Type _) [TopologicalSpace X] :
    (SigmaCompactSpace (TopologyByExample.UniformCone X)) ↔ (SigmaCompactSpace X) :=
  TopologyByExample.UniformCone.sigmaCompactSpace_iff

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-t0» (X : Type _) [TopologicalSpace X] :
    ((T0Space X) → (T0Space (TopologyByExample.UniformCone X))) ∧ ((T0Space (TopologyByExample.UniformCone X)) → (T0Space X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.t0Space, fun _ ↦ TopologyByExample.UniformCone.t0Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-t1» (X : Type _) [TopologicalSpace X] :
    ((T1Space X) → (T1Space (TopologyByExample.UniformCone X))) ∧ ((T1Space (TopologyByExample.UniformCone X)) → (T1Space X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.t1Space, fun _ ↦ TopologyByExample.UniformCone.t1Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-t2» (X : Type _) [TopologicalSpace X] [T2Space X] :
    T2Space (TopologyByExample.UniformCone X) :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-t2-reflection» (X : Type _) [TopologicalSpace X] :
    ((T2Space (TopologyByExample.UniformCone X)) → (T2Space X)) :=
  fun _ ↦ TopologyByExample.UniformCone.t2Space_of

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-urysohn» (X : Type _) [TopologicalSpace X] :
    ((T25Space X) → (T25Space (TopologyByExample.UniformCone X))) ∧ ((T25Space (TopologyByExample.UniformCone X)) → (T25Space X)) :=
  ⟨fun _ ↦ TopologyByExample.UniformCone.t25Space, fun _ ↦ TopologyByExample.UniformCone.t25Space_of⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.uniform-cone-weakly-locally-compact» (X : Type _) [TopologicalSpace X] :
    ((CompactSpace X) → (WeaklyLocallyCompactSpace (TopologyByExample.UniformCone X))) ∧ ((WeaklyLocallyCompactSpace (TopologyByExample.UniformCone X)) → (CompactSpace X)) :=
  ⟨TopologyByExample.UniformCone.weaklyLocallyCompactSpace_iff.mpr, TopologyByExample.UniformCone.weaklyLocallyCompactSpace_iff.mp⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.urysohn-implies-t2» (X : Type _) [TopologicalSpace X] [T25Space X] :
    T2Space X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.weakly-locally-compact-perfectly-normal-implies-first-countable» (X : Type _) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [PerfectlyNormalSpace X] :
    FirstCountableTopology X :=
  TopologyByExample.firstCountableTopology_of_weaklyLocallyCompactSpace_of_perfectlyNormalSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.weakly-locally-compact-t2-biconnected-implies-subsingleton» (X : Type _) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space X] [TopologyByExample.BiconnectedSpace X] :
    Subsingleton X :=
  TopologyByExample.subsingleton_of_weaklyLocallyCompactSpace_of_t2Space_of_biconnectedSpace

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ArcConnectedSpace X) → (TopologyByExample.ArcConnectedSpace Y) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.ArcConnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.ArcConnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.arcConnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.arcConnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.arcConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompactSpace X) → (CompactSpace Y) → (CompactSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompactSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompactSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.compactSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.compactSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.compactSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-completely-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.IsCompletelyMetrizableSpace X) → (TopologicalSpace.IsCompletelyMetrizableSpace Y) → (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologicalSpace.IsCompletelyMetrizableSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologicalSpace.IsCompletelyMetrizableSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.isCompletelyMetrizableSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.isCompletelyMetrizableSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.isCompletelyMetrizableSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-completely-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyNormalSpace X) → (CompletelyNormalSpace Y) → (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompletelyNormalSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompletelyNormalSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.completelyNormalSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.completelyNormalSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.completelyNormalSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-completely-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyRegularSpace X) → (CompletelyRegularSpace Y) → (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompletelyRegularSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge X Y)) → (CompletelyRegularSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.completelyRegularSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.completelyRegularSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.completelyRegularSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PreconnectedSpace X) → (PreconnectedSpace Y) → (PreconnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PreconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (PreconnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PreconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (PreconnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.preconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.preconnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.preconnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-countably-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CountablyCompactSpace X) → (CountablyCompactSpace Y) → (CountablyCompactSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CountablyCompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (CountablyCompactSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (CountablyCompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (CountablyCompactSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.countablyCompactSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.countablyCompactSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.countablyCompactSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-countably-metacompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.CountablyMetacompactSpace X) → (TopologyByExample.CountablyMetacompactSpace Y) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.CountablyMetacompactSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.CountablyMetacompactSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.countablyMetacompactSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.countablyMetacompactSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.countablyMetacompactSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-discrete» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (DiscreteTopology X) → (DiscreteTopology Y) → (DiscreteTopology (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (DiscreteTopology (TopologyByExample.ClosedPointWedge X Y)) → (DiscreteTopology X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (DiscreteTopology (TopologyByExample.ClosedPointWedge X Y)) → (DiscreteTopology Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.discreteTopology_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.discreteTopology_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.discreteTopology_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-dispersion-t1-t1» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T1Space X) → (T1Space Y) → (TopologyByExample.HasDispersionPoint X) → (TopologyByExample.HasDispersionPoint Y) → (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge X Y))) :=
  fun hX hY h1 h2 hd1 hd2 ↦ by let := hX; let := hY; let := h1; let := h2; let := hd1; let := hd2; exact TopologyByExample.ClosedPointWedge.hasDispersionPoint_of_t1_t1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-dispersion-t1-ultra» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T1Space X) → (TopologyByExample.UltraconnectedSpace Y) → (TopologyByExample.HasDispersionPoint X) → (TopologyByExample.HasDispersionPoint Y) → (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge X Y))) :=
  fun hX hY h1 h2 hd1 hd2 ↦ by let := hX; let := hY; let := h1; let := h2; let := hd1; let := hd2; exact TopologyByExample.ClosedPointWedge.hasDispersionPoint_of_t1_ultraconnected

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-dispersion-ultra-t1» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.UltraconnectedSpace X) → (T1Space Y) → (TopologyByExample.HasDispersionPoint X) → (TopologyByExample.HasDispersionPoint Y) → (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge X Y))) :=
  fun hX hY h1 h2 hd1 hd2 ↦ by let := hX; let := hY; let := h1; let := h2; let := hd1; let := hd2; exact TopologyByExample.ClosedPointWedge.hasDispersionPoint_of_ultraconnected_t1

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-functionally-hausdorff» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.FunctionallyHausdorffSpace X) → (TopologyByExample.FunctionallyHausdorffSpace Y) → (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.FunctionallyHausdorffSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.FunctionallyHausdorffSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.functionallyHausdorffSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.functionallyHausdorffSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.functionallyHausdorffSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-has-closed-point» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint (TopologyByExample.ClosedPointWedge X Y))) :=
  TopologyByExample.ClosedPointWedge.hasClosedPoint

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-locally-arc-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.LocallyArcConnectedSpace X) → (TopologyByExample.LocallyArcConnectedSpace Y) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.LocallyArcConnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.LocallyArcConnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.locallyArcConnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyArcConnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyArcConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-locally-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyConnectedSpace X) → (LocallyConnectedSpace Y) → (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (LocallyConnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (LocallyConnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.locallyConnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyConnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-locally-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyPathConnectedSpace X) → (LocallyPathConnectedSpace Y) → (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (LocallyPathConnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (LocallyPathConnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.locallyPathConnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyPathConnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.locallyPathConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-metrizable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.MetrizableSpace X) → (TopologicalSpace.MetrizableSpace Y) → (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologicalSpace.MetrizableSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologicalSpace.MetrizableSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.metrizableSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.metrizableSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.metrizableSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (NormalSpace X) → (NormalSpace Y) → (NormalSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (NormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (NormalSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (NormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (NormalSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.normalSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.normalSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.normalSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-not-biconnected-left» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PreconnectedSpace X) → (PreconnectedSpace Y) → (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.HasDispersionPoint X)) :=
  fun hX hY hc1 hc2 hb ↦ by by_contra hnd; let := hX; let := hY; let := hc1; let := hc2; exact TopologyByExample.ClosedPointWedge.not_biconnectedSpace_of_not_hasDispersionPoint_left hnd hb

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-not-biconnected-right» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial X] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PreconnectedSpace X) → (PreconnectedSpace Y) → (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.HasDispersionPoint Y)) :=
  fun hX hY hc1 hc2 hb ↦ by by_contra hnd; let := hX; let := hY; let := hc1; let := hc2; exact TopologyByExample.ClosedPointWedge.not_biconnectedSpace_of_not_hasDispersionPoint_right hnd hb

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-paracompact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ParacompactSpace X) → (ParacompactSpace Y) → (ParacompactSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ParacompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (ParacompactSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ParacompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (ParacompactSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.paracompactSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.paracompactSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.paracompactSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-path-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.PathPreconnectedSpace X) → (TopologyByExample.PathPreconnectedSpace Y) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.PathPreconnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.PathPreconnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.pathPreconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.pathPreconnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.pathPreconnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-perfectly-normal» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PerfectlyNormalSpace X) → (PerfectlyNormalSpace Y) → (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (PerfectlyNormalSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge X Y)) → (PerfectlyNormalSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.perfectlyNormalSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.perfectlyNormalSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.perfectlyNormalSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-regular» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (RegularSpace X) → (RegularSpace Y) → (RegularSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (RegularSpace (TopologyByExample.ClosedPointWedge X Y)) → (RegularSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (RegularSpace (TopologyByExample.ClosedPointWedge X Y)) → (RegularSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.regularSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.regularSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.regularSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-scattered» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ScatteredSpace X) → (TopologyByExample.ScatteredSpace Y) → (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.ScatteredSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.ScatteredSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.scatteredSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.scatteredSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.scatteredSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-second-countable» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (SecondCountableTopology X) → (SecondCountableTopology Y) → (SecondCountableTopology (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (SecondCountableTopology (TopologyByExample.ClosedPointWedge X Y)) → (SecondCountableTopology X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (SecondCountableTopology (TopologyByExample.ClosedPointWedge X Y)) → (SecondCountableTopology Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.secondCountableTopology_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.secondCountableTopology_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.secondCountableTopology_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-strongly-connected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.StronglyConnectedSpace X) → (TopologyByExample.StronglyConnectedSpace Y) → (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.StronglyConnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.StronglyConnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.stronglyConnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.stronglyConnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.stronglyConnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-t0» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T0Space X) → (T0Space Y) → (T0Space (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T0Space (TopologyByExample.ClosedPointWedge X Y)) → (T0Space X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T0Space (TopologyByExample.ClosedPointWedge X Y)) → (T0Space Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.t0Space_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t0Space_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t0Space_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-t1» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T1Space X) → (T1Space Y) → (T1Space (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T1Space (TopologyByExample.ClosedPointWedge X Y)) → (T1Space X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T1Space (TopologyByExample.ClosedPointWedge X Y)) → (T1Space Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.t1Space_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t1Space_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t1Space_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-t2» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T2Space X) → (T2Space Y) → (T2Space (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T2Space (TopologyByExample.ClosedPointWedge X Y)) → (T2Space X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T2Space (TopologyByExample.ClosedPointWedge X Y)) → (T2Space Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.t2Space_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t2Space_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t2Space_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-totally-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallyDisconnectedSpace X) → (TotallyDisconnectedSpace Y) → (TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TotallyDisconnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TotallyDisconnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.totallyDisconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallyDisconnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallyDisconnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-totally-path-disconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.TotallyPathDisconnectedSpace X) → (TopologyByExample.TotallyPathDisconnectedSpace Y) → (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.TotallyPathDisconnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.TotallyPathDisconnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.totallyPathDisconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallyPathDisconnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallyPathDisconnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-totally-separated» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallySeparatedSpace X) → (TotallySeparatedSpace Y) → (TotallySeparatedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallySeparatedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TotallySeparatedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TotallySeparatedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TotallySeparatedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.totallySeparatedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallySeparatedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.totallySeparatedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-ultraconnected» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.UltraconnectedSpace X) → (TopologyByExample.UltraconnectedSpace Y) → (TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.UltraconnectedSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (TopologyByExample.UltraconnectedSpace (TopologyByExample.ClosedPointWedge X Y)) → (TopologyByExample.UltraconnectedSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.ultraconnectedSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.ultraconnectedSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.ultraconnectedSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-urysohn» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T25Space X) → (T25Space Y) → (T25Space (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T25Space (TopologyByExample.ClosedPointWedge X Y)) → (T25Space X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (T25Space (TopologyByExample.ClosedPointWedge X Y)) → (T25Space Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.t25Space_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t25Space_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.t25Space_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-weakly-locally-compact» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (WeaklyLocallyCompactSpace X) → (WeaklyLocallyCompactSpace Y) → (WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (WeaklyLocallyCompactSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (WeaklyLocallyCompactSpace (TopologyByExample.ClosedPointWedge X Y)) → (WeaklyLocallyCompactSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.weaklyLocallyCompactSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.weaklyLocallyCompactSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.weaklyLocallyCompactSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.wedge-zero-dimensional» (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y] :
    ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ZeroDimensionalSpace X) → (ZeroDimensionalSpace Y) → (ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge X Y))) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge X Y)) → (ZeroDimensionalSpace X)) ∧ ((TopologyByExample.HasClosedPoint X) → (TopologyByExample.HasClosedPoint Y) → (ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge X Y)) → (ZeroDimensionalSpace Y)) :=
  ⟨fun hX hY h1 h2 ↦ by let := hX; let := hY; let := h1; let := h2; exact TopologyByExample.ClosedPointWedge.zeroDimensionalSpace_iff.mpr ⟨inferInstance, inferInstance⟩, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.zeroDimensionalSpace_iff.mp h).1, fun hX hY h ↦ by let := hX; let := hY; exact (TopologyByExample.ClosedPointWedge.zeroDimensionalSpace_iff.mp h).2⟩

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.zero-dimensional-implies-completely-regular» (X : Type _) [TopologicalSpace X] [ZeroDimensionalSpace X] :
    CompletelyRegularSpace X :=
  inferInstance

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.zero-dimensional-locally-compact-implies-compact-open-basis» (X : Type _) [TopologicalSpace X] [ZeroDimensionalSpace X] [LocallyCompactSpace X] :
    PrespectralSpace X :=
  TopologyByExample.prespectralSpace_of_zeroDimensional_of_locallyCompact

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.zero-dimensional-second-countable-t1-implies-embeddable-in-real-line» (X : Type _) [TopologicalSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X] [T1Space X] :
    TopologyByExample.EmbeddableInRealLine X :=
  TopologyByExample.PolishSpaces.zeroDimensional_secondCountable_t1_embeddableInRealLine

-- Retain uniform template binders, including unused topology instances for cardinality rules.
theorem «conditional_rule.zero-dimensional-t0-implies-totally-separated» (X : Type _) [TopologicalSpace X] [ZeroDimensionalSpace X] [T0Space X] :
    TotallySeparatedSpace X :=
  inferInstance

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core
