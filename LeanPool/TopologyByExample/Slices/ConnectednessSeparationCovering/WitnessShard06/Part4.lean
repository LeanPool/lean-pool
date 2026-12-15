/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Prelude
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessCore
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShared00
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShared01
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShared02
import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShared03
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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteLoop
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteTail
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CardinalitySpaceCoverage
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.ClosedSetMetricCollapse
import LeanPool.TopologyByExample.Theorems.CocountableTopology
import LeanPool.TopologyByExample.Theorems.CofiniteTopology
import LeanPool.TopologyByExample.Theorems.CoherentOpenUnion
import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
import LeanPool.TopologyByExample.Theorems.CompactPathlessCone
import LeanPool.TopologyByExample.Theorems.CompactnessVariants
public import LeanPool.TopologyByExample.Theorems.Connectedness
import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
import LeanPool.TopologyByExample.Theorems.DenseFilterExpansion
import LeanPool.TopologyByExample.Theorems.DiamondScatteredQuotient
import LeanPool.TopologyByExample.Theorems.Disconnectedness
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtension
import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionTopology
import LeanPool.TopologyByExample.Theorems.DiscreteNaturalsPower
import LeanPool.TopologyByExample.Theorems.DispersionExamples
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
import LeanPool.TopologyByExample.Theorems.DoubleJones
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.IndiscreteCardinality
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PortAdjunction
import LeanPool.TopologyByExample.Theorems.ProdLex
import LeanPool.TopologyByExample.Theorems.PrueferPart01
import LeanPool.TopologyByExample.Theorems.RayExtensions
import LeanPool.TopologyByExample.Theorems.Realcompact
import LeanPool.TopologyByExample.Theorems.Separation
import LeanPool.TopologyByExample.Theorems.SeparationQuotient
import LeanPool.TopologyByExample.Theorems.SeparationVariants
import LeanPool.TopologyByExample.Theorems.SeqCompactProduct
import LeanPool.TopologyByExample.Theorems.SequentialInverseLimit
import LeanPool.TopologyByExample.Theorems.SigmaDiscreteBase
import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase
import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris
import LeanPool.TopologyByExample.Theorems.SlitCompletion
import LeanPool.TopologyByExample.Theorems.SmallClasses
import LeanPool.TopologyByExample.Theorems.StationaryGraphTail
import LeanPool.TopologyByExample.Theorems.StationaryGraphTopology
import LeanPool.TopologyByExample.Theorems.StationaryOrdinal
import LeanPool.TopologyByExample.Theorems.StoneCechConstruction
import LeanPool.TopologyByExample.Theorems.StoneCechZeroSetConstruction
import LeanPool.TopologyByExample.Theorems.StoneFiniteCode
import LeanPool.TopologyByExample.Theorems.Submetrizable
import LeanPool.TopologyByExample.Theorems.SuslinCarrier
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard06.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises695 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone) (TopologyByExample.HewittStarIndiscreteTail))
    = (fun i ↦ (134491168 : Nat).testBit i.val) :=
  Core.mk_realises 134491168 (dec_false fact1538) (dec_false fact1539) (dec_false fact1540)
    (dec_false fact1541) (dec_false fact1542) (dec_true fact1543) (dec_false fact1544) (dec_false
    fact1545) (dec_false fact1546) (dec_false fact1547) (dec_true fact1548) (dec_true fact1549)
    (dec_false fact1550) (dec_true fact1551) (dec_false fact1552) (dec_false fact1553) (dec_false
    fact1554) (dec_false fact1555) (dec_true fact1556) (dec_false fact1557) (dec_false fact1558)
    (dec_false fact1559) (dec_false fact1560) (dec_false fact1561) (dec_false fact1562) (dec_false
    fact1563) (dec_false fact1564) (dec_true fact1565) (dec_false fact1566) (dec_false fact1567)

/-- Existence of the indicated topological profile. -/
theorem existsRow695 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491168 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.HewittStarIndiscreteTail)), inferInstance, realises695⟩
-- 110000000011011000100000000100: wedge(hewitt-star-doubled-circle, hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness713 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)))) := ⟨fact1568, fact1569, fact1570, fact1571, fact1572,
    fact1573, fact1574, fact1575, fact1576, fact1577, fact1578, fact1579, fact1580, fact1581,
    fact1582, fact1583, fact1584, fact1585, fact1586, fact1587, fact1588, fact1589, fact1590,
    fact1591, fact1592, fact1593, fact1594, fact1595, fact1596, fact1597⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises713 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.HewittTelophase)) = (fun i ↦
    (134507523 : Nat).testBit i.val) :=
  Core.mk_realises 134507523 (dec_true fact1568) (dec_true fact1569) (dec_false fact1570)
    (dec_false fact1571) (dec_false fact1572) (dec_false fact1573) (dec_false fact1574) (dec_false
    fact1575) (dec_false fact1576) (dec_false fact1577) (dec_true fact1578) (dec_true fact1579)
    (dec_false fact1580) (dec_true fact1581) (dec_true fact1582) (dec_false fact1583) (dec_false
    fact1584) (dec_false fact1585) (dec_true fact1586) (dec_false fact1587) (dec_false fact1588)
    (dec_false fact1589) (dec_false fact1590) (dec_false fact1591) (dec_false fact1592) (dec_false
    fact1593) (dec_false fact1594) (dec_true fact1595) (dec_false fact1596) (dec_false fact1597)

/-- Existence of the indicated topological profile. -/
theorem existsRow713 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507523 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.HewittTelophase)), inferInstance, realises713⟩
-- 000001000011011000100000000100: hewitt-star-indiscrete-tail

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness714 : (¬(T0Space TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(T1Space
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(T2Space
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(T25Space
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (RegularSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(NormalSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (PreconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittStarIndiscreteTail) ∧ (¬(CompactSpace
    TopologyByExample.HewittStarIndiscreteTail)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittStarIndiscreteTail)) := ⟨fact462, fact464, fact460, fact461, fact469,
    fact454, fact472, fact475, fact477, fact479, fact456, fact458, fact459, fact558, fact457,
    fact486, fact1598, fact1492, fact455, fact494, fact496, fact498, fact500, fact502, fact493,
    fact505, fact507, fact1132, fact510, fact512⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises714 : Core.studyRow (TopologyByExample.HewittStarIndiscreteTail) = (fun i ↦
    (134507552 : Nat).testBit i.val) :=
  Core.mk_realises 134507552 (dec_false fact462) (dec_false fact464) (dec_false fact460) (dec_false
    fact461) (dec_false fact469) (dec_true fact454) (dec_false fact472) (dec_false fact475)
    (dec_false fact477) (dec_false fact479) (dec_true fact456) (dec_true fact458) (dec_false
    fact459) (dec_true fact558) (dec_true fact457) (dec_false fact486) (dec_false fact1598)
    (dec_false fact1492) (dec_true fact455) (dec_false fact494) (dec_false fact496) (dec_false
    fact498) (dec_false fact500) (dec_false fact502) (dec_false fact493) (dec_false fact505)
    (dec_false fact507) (dec_true fact1132) (dec_false fact510) (dec_false fact512)

/-- Existence of the indicated topological profile. -/
theorem existsRow714 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507552 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittStarIndiscreteTail), inferInstance, realises714⟩
-- 000000000011111000100000000100: wedge(hewitt-star-indiscrete-loop, cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness719 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)))) := ⟨fact1599, fact1600, fact1601, fact1602, fact1603, fact1604,
    fact1605, fact1606, fact1607, fact1608, fact1609, fact1610, fact1611, fact1612, fact1613,
    fact1614, fact1615, fact1616, fact1617, fact1618, fact1619, fact1620, fact1621, fact1622,
    fact1623, fact1624, fact1625, fact1626, fact1627, fact1628⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises719 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarIndiscreteLoop) (CofiniteTopology ℝ)) = (fun i ↦ (134511616 :
    Nat).testBit i.val) :=
  Core.mk_realises 134511616 (dec_false fact1599) (dec_false fact1600) (dec_false fact1601)
    (dec_false fact1602) (dec_false fact1603) (dec_false fact1604) (dec_false fact1605) (dec_false
    fact1606) (dec_false fact1607) (dec_false fact1608) (dec_true fact1609) (dec_true fact1610)
    (dec_true fact1611) (dec_true fact1612) (dec_true fact1613) (dec_false fact1614) (dec_false
    fact1615) (dec_false fact1616) (dec_true fact1617) (dec_false fact1618) (dec_false fact1619)
    (dec_false fact1620) (dec_false fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false
    fact1624) (dec_false fact1625) (dec_true fact1626) (dec_false fact1627) (dec_false fact1628)

/-- Existence of the indicated topological profile. -/
theorem existsRow719 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511616 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarIndiscreteLoop)
    (CofiniteTopology ℝ)), inferInstance, realises719⟩
-- 000001000011111000100000000100: hewitt-star-indiscrete-loop

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness722 : (¬(T0Space TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(T1Space
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(T2Space
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(T25Space
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (RegularSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(NormalSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (PreconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittStarIndiscreteLoop) ∧ (¬(CompactSpace
    TopologyByExample.HewittStarIndiscreteLoop)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittStarIndiscreteLoop)) := ⟨fact612, fact614, fact610, fact611, fact1056,
    fact607, fact1060, fact1064, fact1066, fact1068, fact625, fact628, fact627, fact631, fact608,
    fact609, fact1629, fact1631, fact624, fact1081, fact1083, fact1085, fact1087, fact1090,
    fact1080, fact1093, fact1095, fact1097, fact1100, fact1102⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises722 : Core.studyRow (TopologyByExample.HewittStarIndiscreteLoop) = (fun i ↦
    (134511648 : Nat).testBit i.val) :=
  Core.mk_realises 134511648 (dec_false fact612) (dec_false fact614) (dec_false fact610) (dec_false
    fact611) (dec_false fact1056) (dec_true fact607) (dec_false fact1060) (dec_false fact1064)
    (dec_false fact1066) (dec_false fact1068) (dec_true fact625) (dec_true fact628) (dec_true
    fact627) (dec_true fact631) (dec_true fact608) (dec_false fact609) (dec_false fact1629)
    (dec_false fact1631) (dec_true fact624) (dec_false fact1081) (dec_false fact1083) (dec_false
    fact1085) (dec_false fact1087) (dec_false fact1090) (dec_false fact1080) (dec_false fact1093)
    (dec_false fact1095) (dec_true fact1097) (dec_false fact1100) (dec_false fact1102)

/-- Existence of the indicated topological profile. -/
theorem existsRow722 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511648 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittStarIndiscreteLoop), inferInstance, realises722⟩
-- 000000000011011100100000000100: wedge(hewitt-telophase, open-extension(interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness727 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) := ⟨fact1632,
    fact1633, fact1634, fact1635, fact1636, fact1637, fact1638, fact1639, fact1640, fact1641,
    fact1642, fact1643, fact1644, fact1645, fact1646, fact1647, fact1648, fact1649, fact1650,
    fact1651, fact1652, fact1653, fact1654, fact1655, fact1656, fact1657, fact1658, fact1659,
    fact1660, fact1661⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises727 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) = (fun i ↦ (134540288 : Nat).testBit i.val) :=
  Core.mk_realises 134540288 (dec_false fact1632) (dec_false fact1633) (dec_false fact1634)
    (dec_false fact1635) (dec_false fact1636) (dec_false fact1637) (dec_false fact1638) (dec_false
    fact1639) (dec_false fact1640) (dec_false fact1641) (dec_true fact1642) (dec_true fact1643)
    (dec_false fact1644) (dec_true fact1645) (dec_true fact1646) (dec_true fact1647) (dec_false
    fact1648) (dec_false fact1649) (dec_true fact1650) (dec_false fact1651) (dec_false fact1652)
    (dec_false fact1653) (dec_false fact1654) (dec_false fact1655) (dec_false fact1656) (dec_false
    fact1657) (dec_false fact1658) (dec_true fact1659) (dec_false fact1660) (dec_false fact1661)

/-- Existence of the indicated topological profile. -/
theorem existsRow727 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134540288 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))), inferInstance,
    realises727⟩
-- 100000000011011100100000000100: wedge(hewitt-telophase, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness728 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)))) := ⟨fact1662, fact1663, fact1664, fact1665,
    fact1666, fact1667, fact1668, fact1669, fact1670, fact1671, fact1672, fact1673, fact1674,
    fact1675, fact1676, fact1677, fact1678, fact1679, fact1680, fact1681, fact1682, fact1683,
    fact1684, fact1685, fact1686, fact1687, fact1688, fact1689, fact1690, fact1691⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises728 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittTelophase) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (134540289 : Nat).testBit i.val) :=
  Core.mk_realises 134540289 (dec_true fact1662) (dec_false fact1663) (dec_false fact1664)
    (dec_false fact1665) (dec_false fact1666) (dec_false fact1667) (dec_false fact1668) (dec_false
    fact1669) (dec_false fact1670) (dec_false fact1671) (dec_true fact1672) (dec_true fact1673)
    (dec_false fact1674) (dec_true fact1675) (dec_true fact1676) (dec_true fact1677) (dec_false
    fact1678) (dec_false fact1679) (dec_true fact1680) (dec_false fact1681) (dec_false fact1682)
    (dec_false fact1683) (dec_false fact1684) (dec_false fact1685) (dec_false fact1686) (dec_false
    fact1687) (dec_false fact1688) (dec_true fact1689) (dec_false fact1690) (dec_false fact1691)

/-- Existence of the indicated topological profile. -/
theorem existsRow728 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134540289 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittTelophase)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises728⟩
-- 110000000011011100100000000100: hewitt-telophase

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness729 : (T0Space TopologyByExample.HewittTelophase) ∧ (T1Space
    TopologyByExample.HewittTelophase) ∧ (¬(T2Space TopologyByExample.HewittTelophase)) ∧
    (¬(T25Space TopologyByExample.HewittTelophase)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.HewittTelophase)) ∧
    (¬(RegularSpace TopologyByExample.HewittTelophase)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(NormalSpace TopologyByExample.HewittTelophase)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.HewittTelophase)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittTelophase)) ∧ (PreconnectedSpace TopologyByExample.HewittTelophase) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.HewittTelophase) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.HewittTelophase)) ∧
    (LocallyConnectedSpace TopologyByExample.HewittTelophase) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HewittTelophase) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittTelophase) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittTelophase)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittTelophase) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittTelophase)) ∧ (¬(DiscreteTopology TopologyByExample.HewittTelophase)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.HewittTelophase)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.HewittTelophase)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.HewittTelophase) ∧
    (¬(CompactSpace TopologyByExample.HewittTelophase)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittTelophase)) := ⟨Shared01.fact302, Shared01.fact292, Shared01.fact303,
    Shared01.fact306, Shared01.fact291, Shared01.fact299, Shared01.fact287, Shared01.fact284,
    Shared01.fact285, Shared01.fact298, Shared01.fact288, Shared01.fact297, Shared01.fact276,
    Shared01.fact296, Shared01.fact295, Shared01.fact282, fact1692, fact1693, Shared01.fact281,
    Shared01.fact304, Shared01.fact300, Shared01.fact305, Shared01.fact307, Shared01.fact301,
    Shared01.fact289, Shared01.fact279, Shared01.fact280, fact987, Shared01.fact278,
    Shared01.fact277⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises729 : Core.studyRow (TopologyByExample.HewittTelophase) = (fun i ↦ (134540291 :
    Nat).testBit i.val) :=
  Core.mk_realises 134540291 (dec_true Shared01.fact302) (dec_true Shared01.fact292) (dec_false
    Shared01.fact303) (dec_false Shared01.fact306) (dec_false Shared01.fact291) (dec_false
    Shared01.fact299) (dec_false Shared01.fact287) (dec_false Shared01.fact284) (dec_false
    Shared01.fact285) (dec_false Shared01.fact298) (dec_true Shared01.fact288) (dec_true
    Shared01.fact297) (dec_false Shared01.fact276) (dec_true Shared01.fact296) (dec_true
    Shared01.fact295) (dec_true Shared01.fact282) (dec_false fact1692) (dec_false fact1693)
    (dec_true Shared01.fact281) (dec_false Shared01.fact304) (dec_false Shared01.fact300)
    (dec_false Shared01.fact305) (dec_false Shared01.fact307) (dec_false Shared01.fact301)
    (dec_false Shared01.fact289) (dec_false Shared01.fact279) (dec_false Shared01.fact280)
    (dec_true fact987) (dec_false Shared01.fact278) (dec_false Shared01.fact277)

/-- Existence of the indicated topological profile. -/
theorem existsRow729 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134540291 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittTelophase), inferInstance, realises729⟩
-- 000000000011111100100000000100: interlocking-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness730 : (¬(T0Space TopologyByExample.InterlockingInterval)) ∧ (¬(T1Space
    TopologyByExample.InterlockingInterval)) ∧ (¬(T2Space TopologyByExample.InterlockingInterval))
    ∧ (¬(T25Space TopologyByExample.InterlockingInterval)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.InterlockingInterval)) ∧
    (¬(RegularSpace TopologyByExample.InterlockingInterval)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(NormalSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.InterlockingInterval)) ∧ (PreconnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (LocallyConnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (LocallyPathConnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.InterlockingInterval)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.InterlockingInterval) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(DiscreteTopology
    TopologyByExample.InterlockingInterval)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.InterlockingInterval)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.InterlockingInterval) ∧ (¬(CompactSpace
    TopologyByExample.InterlockingInterval)) ∧ (¬(ParacompactSpace
    TopologyByExample.InterlockingInterval)) := ⟨Shared01.fact167, Shared01.fact169, fact1249,
    fact1251, fact1253, fact1257, Shared00.fact472, Shared00.fact481, Shared01.fact671, fact1262,
    Shared01.fact163, Shared01.fact162, Shared01.fact156, Shared01.fact161, Shared01.fact165,
    Shared01.fact158, Shared00.fact463, fact1694, Shared00.fact470, Shared01.fact170,
    Shared01.fact680, fact1695, Shared00.fact489, Shared01.fact691, fact1696, fact1279, fact1284,
    Shared00.fact476, Shared00.fact465, Shared00.fact482⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises730 : Core.studyRow (TopologyByExample.InterlockingInterval) = (fun i ↦ (134544384
    : Nat).testBit i.val) :=
  Core.mk_realises 134544384 (dec_false Shared01.fact167) (dec_false Shared01.fact169) (dec_false
    fact1249) (dec_false fact1251) (dec_false fact1253) (dec_false fact1257) (dec_false
    Shared00.fact472) (dec_false Shared00.fact481) (dec_false Shared01.fact671) (dec_false
    fact1262) (dec_true Shared01.fact163) (dec_true Shared01.fact162) (dec_true Shared01.fact156)
    (dec_true Shared01.fact161) (dec_true Shared01.fact165) (dec_true Shared01.fact158) (dec_false
    Shared00.fact463) (dec_false fact1694) (dec_true Shared00.fact470) (dec_false Shared01.fact170)
    (dec_false Shared01.fact680) (dec_false fact1695) (dec_false Shared00.fact489) (dec_false
    Shared01.fact691) (dec_false fact1696) (dec_false fact1279) (dec_false fact1284) (dec_true
    Shared00.fact476) (dec_false Shared00.fact465) (dec_false Shared00.fact482)

/-- Existence of the indicated topological profile. -/
theorem existsRow730 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544384 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.InterlockingInterval), inferInstance, realises730⟩
-- 000000010011000000000000000101: wedge(real-line, indiscrete-loop-blowup(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness911 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) := ⟨fact1697,
    fact1698, fact1699, fact1700, fact1701, fact1702, fact1703, fact1704, fact1705, fact1707,
    fact1708, fact1710, fact1712, fact1713, fact1715, fact1717, fact1718, fact1722, fact1723,
    fact1725, fact1727, fact1729, fact1731, fact1733, fact1735, fact1737, fact1739, fact1740,
    fact1741, fact1742⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises911 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))) = (fun i ↦
    (671091840 : Nat).testBit i.val) :=
  Core.mk_realises 671091840 (dec_false fact1697) (dec_false fact1698) (dec_false fact1699)
    (dec_false fact1700) (dec_false fact1701) (dec_false fact1702) (dec_false fact1703) (dec_true
    fact1704) (dec_false fact1705) (dec_false fact1707) (dec_true fact1708) (dec_true fact1710)
    (dec_false fact1712) (dec_false fact1713) (dec_false fact1715) (dec_false fact1717) (dec_false
    fact1718) (dec_false fact1722) (dec_false fact1723) (dec_false fact1725) (dec_false fact1727)
    (dec_false fact1729) (dec_false fact1731) (dec_false fact1733) (dec_false fact1735) (dec_false
    fact1737) (dec_false fact1739) (dec_true fact1740) (dec_false fact1741) (dec_true fact1742)

/-- Existence of the indicated topological profile. -/
theorem existsRow911 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091840 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))), inferInstance, realises911⟩
-- 100000010011000000000000000101: wedge(integer-broom, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness912 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (ℝ))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ))))
    ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (ℝ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (ℝ)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ))) := ⟨fact1743, fact1744, fact1745, fact1746, fact1747,
    fact1748, fact1749, fact1750, fact1751, fact1752, fact1753, fact1754, fact1755, fact1756,
    fact1757, fact1758, fact1760, fact1762, fact1759, fact1763, fact1764, fact1765, fact1766,
    fact1767, fact1768, fact1769, fact1770, fact1771, fact1772, fact1773⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises912 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (ℝ)) = (fun i ↦ (671091841 : Nat).testBit i.val) :=
  Core.mk_realises 671091841 (dec_true fact1743) (dec_false fact1744) (dec_false fact1745)
    (dec_false fact1746) (dec_false fact1747) (dec_false fact1748) (dec_false fact1749) (dec_true
    fact1750) (dec_false fact1751) (dec_false fact1752) (dec_true fact1753) (dec_true fact1754)
    (dec_false fact1755) (dec_false fact1756) (dec_false fact1757) (dec_false fact1758) (dec_false
    fact1760) (dec_false fact1762) (dec_false fact1759) (dec_false fact1763) (dec_false fact1764)
    (dec_false fact1765) (dec_false fact1766) (dec_false fact1767) (dec_false fact1768) (dec_false
    fact1769) (dec_false fact1770) (dec_true fact1771) (dec_false fact1772) (dec_true fact1773)

/-- Existence of the indicated topological profile. -/
theorem existsRow912 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091841 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom) (ℝ)), inferInstance,
    realises912⟩
-- 100000010011100000000000000101: wedge(real-line, uniform-cone(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness922 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) := ⟨fact1775, fact1776,
    fact1777, fact1779, fact1781, fact1783, fact1785, fact1787, fact1789, fact1791, fact1792,
    fact1793, fact1795, fact1796, fact1798, fact1800, fact1802, fact1804, fact1801, fact1805,
    fact1806, fact1807, fact1808, fact1809, fact1810, fact1812, fact1814, fact1815, fact1816,
    fact1817⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises922 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) = (fun i ↦ (671095937 :
    Nat).testBit i.val) :=
  Core.mk_realises 671095937 (dec_true fact1775) (dec_false fact1776) (dec_false fact1777)
    (dec_false fact1779) (dec_false fact1781) (dec_false fact1783) (dec_false fact1785) (dec_true
    fact1787) (dec_false fact1789) (dec_false fact1791) (dec_true fact1792) (dec_true fact1793)
    (dec_true fact1795) (dec_false fact1796) (dec_false fact1798) (dec_false fact1800) (dec_false
    fact1802) (dec_false fact1804) (dec_false fact1801) (dec_false fact1805) (dec_false fact1806)
    (dec_false fact1807) (dec_false fact1808) (dec_false fact1809) (dec_false fact1810) (dec_false
    fact1812) (dec_false fact1814) (dec_true fact1815) (dec_false fact1816) (dec_true fact1817)

/-- Existence of the indicated topological profile. -/
theorem existsRow922 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671095937 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))), inferInstance, realises922⟩
-- 000000011010010000000000000101: wedge(indiscrete-pair-open-extension, bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness951 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier))) := ⟨fact159, fact1819, fact1821, fact1823,
    fact1825, fact1827, fact1829, fact168, fact171, fact1831, fact175, fact177, fact179, fact182,
    fact184, fact186, fact1833, fact188, fact1832, fact1835, fact1836, fact1837, fact1838,
    fact1839, fact1840, fact1842, fact1843, fact1846, fact1847, fact1849⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises951 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (671098240 : Nat).testBit i.val) :=
  Core.mk_realises 671098240 (dec_false fact159) (dec_false fact1819) (dec_false fact1821)
    (dec_false fact1823) (dec_false fact1825) (dec_false fact1827) (dec_false fact1829) (dec_true
    fact168) (dec_true fact171) (dec_false fact1831) (dec_true fact175) (dec_false fact177)
    (dec_false fact179) (dec_true fact182) (dec_false fact184) (dec_false fact186) (dec_false
    fact1833) (dec_false fact188) (dec_false fact1832) (dec_false fact1835) (dec_false fact1836)
    (dec_false fact1837) (dec_false fact1838) (dec_false fact1839) (dec_false fact1840) (dec_false
    fact1842) (dec_false fact1843) (dec_true fact1846) (dec_false fact1847) (dec_true fact1849)

/-- Existence of the indicated topological profile. -/
theorem existsRow951 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098240 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (TopologyByExample.BernsteinPlane.carrier)), inferInstance, realises951⟩
-- 100000010011111000000000000101: wedge(real-line, open-extension(hewitt-star-doubled-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1004 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact1850, fact1851, fact1852, fact1853,
    fact1854, fact1855, fact1856, fact1857, fact1858, fact1859, fact1860, fact1861, fact1862,
    fact1863, fact1864, fact1865, fact1867, fact1868, fact1866, fact1869, fact1870, fact1871,
    fact1872, fact1873, fact1874, fact1875, fact1876, fact1877, fact1878, fact1879⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1004 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) = (fun i ↦
    (671120513 : Nat).testBit i.val) :=
  Core.mk_realises 671120513 (dec_true fact1850) (dec_false fact1851) (dec_false fact1852)
    (dec_false fact1853) (dec_false fact1854) (dec_false fact1855) (dec_false fact1856) (dec_true
    fact1857) (dec_false fact1858) (dec_false fact1859) (dec_true fact1860) (dec_true fact1861)
    (dec_true fact1862) (dec_true fact1863) (dec_true fact1864) (dec_false fact1865) (dec_false
    fact1867) (dec_false fact1868) (dec_false fact1866) (dec_false fact1869) (dec_false fact1870)
    (dec_false fact1871) (dec_false fact1872) (dec_false fact1873) (dec_false fact1874) (dec_false
    fact1875) (dec_false fact1876) (dec_true fact1877) (dec_false fact1878) (dec_true fact1879)

/-- Existence of the indicated topological profile. -/
theorem existsRow1004 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120513 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))), inferInstance, realises1004⟩
-- 000000010000011100000000000101: sum(discrete-naturals, open-extension(interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1013 : (¬(T0Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T25Space
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(RegularSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(CompletelyRegularSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (NormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyNormalSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(PerfectlyNormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(PreconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyPathConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TotallyDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallySeparatedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(ZeroDimensionalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (ParacompactSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) := ⟨fact1880, fact1881, fact1882, fact1883,
    fact1884, fact1885, fact1886, fact1887, fact1888, fact1889, fact1893, fact1894, fact1895,
    fact1896, fact1897, fact1898, fact1899, fact1901, fact1900, fact1902, fact1903, fact1904,
    fact1905, fact1906, fact1907, fact1908, fact1909, fact1910, fact1911, fact1912⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1013 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) = (fun i ↦ (671146112 : Nat).testBit i.val) :=
  Core.mk_realises 671146112 (dec_false fact1880) (dec_false fact1881) (dec_false fact1882)
    (dec_false fact1883) (dec_false fact1884) (dec_false fact1885) (dec_false fact1886) (dec_true
    fact1887) (dec_false fact1888) (dec_false fact1889) (dec_false fact1893) (dec_false fact1894)
    (dec_false fact1895) (dec_true fact1896) (dec_true fact1897) (dec_true fact1898) (dec_false
    fact1899) (dec_false fact1901) (dec_false fact1900) (dec_false fact1902) (dec_false fact1903)
    (dec_false fact1904) (dec_false fact1905) (dec_false fact1906) (dec_false fact1907) (dec_false
    fact1908) (dec_false fact1909) (dec_true fact1910) (dec_false fact1911) (dec_true fact1912)

/-- Existence of the indicated topological profile. -/
theorem existsRow1013 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671146112 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))),
    inferInstance, realises1013⟩
-- 000000000011111100100000000101: product(khalimsky-line, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1069 : (¬(T0Space ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.KhalimskyLine) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ)
    ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology
    (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine)
    × (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤))) := ⟨fact1914, fact1915, fact1916,
    fact1917, fact1918, fact1919, fact1920, fact1921, fact1922, fact1923, fact1924, fact1925,
    fact1926, fact1927, fact1928, fact1929, fact1930, fact1931, fact1932, fact1933, fact1934,
    fact1935, fact1936, fact1937, fact1938, fact1939, fact1940, fact1941, fact1942, fact1943⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1069 : Core.studyRow ((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)) =
    (fun i ↦ (671415296 : Nat).testBit i.val) :=
  Core.mk_realises 671415296 (dec_false fact1914) (dec_false fact1915) (dec_false fact1916)
    (dec_false fact1917) (dec_false fact1918) (dec_false fact1919) (dec_false fact1920) (dec_false
    fact1921) (dec_false fact1922) (dec_false fact1923) (dec_true fact1924) (dec_true fact1925)
    (dec_true fact1926) (dec_true fact1927) (dec_true fact1928) (dec_true fact1929) (dec_false
    fact1930) (dec_false fact1931) (dec_true fact1932) (dec_false fact1933) (dec_false fact1934)
    (dec_false fact1935) (dec_false fact1936) (dec_false fact1937) (dec_false fact1938) (dec_false
    fact1939) (dec_false fact1940) (dec_true fact1941) (dec_false fact1942) (dec_true fact1943)

/-- Existence of the indicated topological profile. -/
theorem existsRow1069 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671415296 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) × (WithTopology (ℝ) ⊤)), inferInstance, realises1069⟩
-- 000000010000000000000000000111: sum(integer-broom, indiscrete-loop-blowup(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1166 : (¬(T0Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (¬(T1Space
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (CompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧ (ParacompactSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) := ⟨fact1944, fact1945, fact1946, fact1947, fact1948,
    fact1949, fact1950, fact1951, fact1952, fact1953, fact1955, fact1956, fact1957, fact1958,
    fact1959, fact1960, fact1961, fact1962, fact1963, fact1964, fact1965, fact1966, fact1967,
    fact1968, fact1969, fact1970, fact1971, fact1972, fact1973, fact1974⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1166 : Core.studyRow ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))) = (fun i ↦
    (939524224 : Nat).testBit i.val) :=
  Core.mk_realises 939524224 (dec_false fact1944) (dec_false fact1945) (dec_false fact1946)
    (dec_false fact1947) (dec_false fact1948) (dec_false fact1949) (dec_false fact1950) (dec_true
    fact1951) (dec_false fact1952) (dec_false fact1953) (dec_false fact1955) (dec_false fact1956)
    (dec_false fact1957) (dec_false fact1958) (dec_false fact1959) (dec_false fact1960) (dec_false
    fact1961) (dec_false fact1962) (dec_false fact1963) (dec_false fact1964) (dec_false fact1965)
    (dec_false fact1966) (dec_false fact1967) (dec_false fact1968) (dec_false fact1969) (dec_false
    fact1970) (dec_false fact1971) (dec_true fact1972) (dec_true fact1973) (dec_true fact1974)

/-- Existence of the indicated topological profile. -/
theorem existsRow1166 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524224 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))), inferInstance, realises1166⟩
-- 100000010000000000000000000111: sum(integer-broom, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1167 : (T0Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.IntegerBroom)
    ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom)
    ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (CompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom))) := ⟨fact1975, fact1976, fact1977, fact1978, fact1979,
    fact1980, fact1981, fact1982, fact1983, fact1984, fact1985, fact1986, fact1987, fact1988,
    fact1989, fact1990, fact1991, fact1992, fact1993, fact1994, fact1995, fact1996, fact1997,
    fact1998, fact1999, fact2000, fact2001, fact2002, fact2003, fact2004⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1167 : Core.studyRow ((TopologyByExample.IntegerBroom) ⊕
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (939524225 : Nat).testBit i.val) :=
  Core.mk_realises 939524225 (dec_true fact1975) (dec_false fact1976) (dec_false fact1977)
    (dec_false fact1978) (dec_false fact1979) (dec_false fact1980) (dec_false fact1981) (dec_true
    fact1982) (dec_false fact1983) (dec_false fact1984) (dec_false fact1985) (dec_false fact1986)
    (dec_false fact1987) (dec_false fact1988) (dec_false fact1989) (dec_false fact1990) (dec_false
    fact1991) (dec_false fact1992) (dec_false fact1993) (dec_false fact1994) (dec_false fact1995)
    (dec_false fact1996) (dec_false fact1997) (dec_false fact1998) (dec_false fact1999) (dec_false
    fact2000) (dec_false fact2001) (dec_true fact2002) (dec_true fact2003) (dec_true fact2004)

/-- Existence of the indicated topological profile. -/
theorem existsRow1167 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524225 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) ⊕ (TopologyByExample.IntegerBroom)), inferInstance,
    realises1167⟩
-- 000000010011000000000000000111: indiscrete-loop-blowup(integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1192 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) := ⟨Shared00.fact351, Shared00.fact352, Shared00.fact340,
    Shared00.fact341, Shared00.fact342, Shared00.fact339, Shared00.fact328, Shared00.fact348,
    Shared00.fact324, fact1706, Shared00.fact332, fact1709, fact1711, Shared00.fact346, fact1714,
    fact1716, Shared00.fact321, Shared00.fact344, fact1719, fact1724, fact1726, fact1728, fact1730,
    fact1732, fact1734, fact1736, fact1738, Shared00.fact336, Shared00.fact322, Shared00.fact350⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1192 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (939527296 : Nat).testBit i.val) :=
  Core.mk_realises 939527296 (dec_false Shared00.fact351) (dec_false Shared00.fact352) (dec_false
    Shared00.fact340) (dec_false Shared00.fact341) (dec_false Shared00.fact342) (dec_false
    Shared00.fact339) (dec_false Shared00.fact328) (dec_true Shared00.fact348) (dec_false
    Shared00.fact324) (dec_false fact1706) (dec_true Shared00.fact332) (dec_true fact1709)
    (dec_false fact1711) (dec_false Shared00.fact346) (dec_false fact1714) (dec_false fact1716)
    (dec_false Shared00.fact321) (dec_false Shared00.fact344) (dec_false fact1719) (dec_false
    fact1724) (dec_false fact1726) (dec_false fact1728) (dec_false fact1730) (dec_false fact1732)
    (dec_false fact1734) (dec_false fact1736) (dec_false fact1738) (dec_true Shared00.fact336)
    (dec_true Shared00.fact322) (dec_true Shared00.fact350)

/-- Existence of the indicated topological profile. -/
theorem existsRow1192 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527296 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom)), inferInstance,
    realises1192⟩
-- 100000010011000000000000000111: wedge(integer-broom, uniform-cone(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1193 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) := ⟨fact2005, fact2006,
    fact2007, fact2008, fact2009, fact2010, fact2011, fact2012, fact2013, fact2014, fact2015,
    fact2016, fact2017, fact2018, fact2019, fact2020, fact2022, fact2025, fact2021, fact2026,
    fact2027, fact2028, fact2029, fact2030, fact2031, fact2032, fact2033, fact2034, fact2035,
    fact2036⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1193 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) = (fun i ↦ (939527297 : Nat).testBit i.val) :=
  Core.mk_realises 939527297 (dec_true fact2005) (dec_false fact2006) (dec_false fact2007)
    (dec_false fact2008) (dec_false fact2009) (dec_false fact2010) (dec_false fact2011) (dec_true
    fact2012) (dec_false fact2013) (dec_false fact2014) (dec_true fact2015) (dec_true fact2016)
    (dec_false fact2017) (dec_false fact2018) (dec_false fact2019) (dec_false fact2020) (dec_false
    fact2022) (dec_false fact2025) (dec_false fact2021) (dec_false fact2026) (dec_false fact2027)
    (dec_false fact2028) (dec_false fact2029) (dec_false fact2030) (dec_false fact2031) (dec_false
    fact2032) (dec_false fact2033) (dec_true fact2034) (dec_true fact2035) (dec_true fact2036)

/-- Existence of the indicated topological profile. -/
theorem existsRow1193 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527297 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))), inferInstance, realises1193⟩
-- 000000010011100000000000000111: indiscrete-loop-blowup(uniform-cone(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1202 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) := ⟨fact2037, fact2038, fact2042, fact2043, fact2044,
    fact2041, fact2045, fact2046, fact2047, fact2048, fact2049, fact2050, fact2051, fact2052,
    fact2053, fact2054, fact2055, fact2056, fact2057, fact2058, fact2059, fact2060, fact2061,
    fact2062, fact2063, fact2064, fact2065, fact2066, fact2067, fact2068⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1202 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) = (fun i ↦ (939531392 :
    Nat).testBit i.val) :=
  Core.mk_realises 939531392 (dec_false fact2037) (dec_false fact2038) (dec_false fact2042)
    (dec_false fact2043) (dec_false fact2044) (dec_false fact2041) (dec_false fact2045) (dec_true
    fact2046) (dec_false fact2047) (dec_false fact2048) (dec_true fact2049) (dec_true fact2050)
    (dec_true fact2051) (dec_false fact2052) (dec_false fact2053) (dec_false fact2054) (dec_false
    fact2055) (dec_false fact2056) (dec_false fact2057) (dec_false fact2058) (dec_false fact2059)
    (dec_false fact2060) (dec_false fact2061) (dec_false fact2062) (dec_false fact2063) (dec_false
    fact2064) (dec_false fact2065) (dec_true fact2066) (dec_true fact2067) (dec_true fact2068)

/-- Existence of the indicated topological profile. -/
theorem existsRow1202 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531392 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))), inferInstance, realises1202⟩
-- 100000010011100000000000000111: uniform-cone(integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1203 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) ∧
    (¬(T1Space (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))) := ⟨Shared01.fact1057,
    Shared01.fact1064, fact931, fact1778, fact1780, fact1782, fact1784, fact1786, fact1788,
    fact1790, Shared01.fact1045, Shared01.fact1044, fact1794, Shared01.fact1051, fact1797,
    fact1799, Shared01.fact1041, fact2069, Shared01.fact1054, Shared01.fact1065, fact2070,
    fact2071, fact2072, fact2073, fact2074, fact1811, fact1813, Shared01.fact1049,
    Shared01.fact1043, Shared01.fact1053⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1203 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (939531393 : Nat).testBit i.val) :=
  Core.mk_realises 939531393 (dec_true Shared01.fact1057) (dec_false Shared01.fact1064) (dec_false
    fact931) (dec_false fact1778) (dec_false fact1780) (dec_false fact1782) (dec_false fact1784)
    (dec_true fact1786) (dec_false fact1788) (dec_false fact1790) (dec_true Shared01.fact1045)
    (dec_true Shared01.fact1044) (dec_true fact1794) (dec_false Shared01.fact1051) (dec_false
    fact1797) (dec_false fact1799) (dec_false Shared01.fact1041) (dec_false fact2069) (dec_false
    Shared01.fact1054) (dec_false Shared01.fact1065) (dec_false fact2070) (dec_false fact2071)
    (dec_false fact2072) (dec_false fact2073) (dec_false fact2074) (dec_false fact1811) (dec_false
    fact1813) (dec_true Shared01.fact1049) (dec_true Shared01.fact1043) (dec_true
    Shared01.fact1053)

/-- Existence of the indicated topological profile. -/
theorem existsRow1203 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531393 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)), inferInstance, realises1203⟩
-- 000000011010010000000000000111: wedge(indiscrete-pair-open-extension, closed-long-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1230 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay))))
    ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)) (OnePoint TopologyByExample.LongRay)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay)))
    ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay)))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay))) := ⟨fact2075, fact2076, fact2077,
    fact2078, fact2079, fact2080, fact2081, fact2082, fact2083, fact2084, fact2085, fact2086,
    fact2087, fact2088, fact2089, fact2090, fact2093, fact2094, fact2095, fact2096, fact2097,
    fact2098, fact2099, fact2100, fact2101, fact2102, fact2103, fact2104, fact2106, fact2107⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1230 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) (OnePoint TopologyByExample.LongRay)) =
    (fun i ↦ (939533696 : Nat).testBit i.val) :=
  Core.mk_realises 939533696 (dec_false fact2075) (dec_false fact2076) (dec_false fact2077)
    (dec_false fact2078) (dec_false fact2079) (dec_false fact2080) (dec_false fact2081) (dec_true
    fact2082) (dec_true fact2083) (dec_false fact2084) (dec_true fact2085) (dec_false fact2086)
    (dec_false fact2087) (dec_true fact2088) (dec_false fact2089) (dec_false fact2090) (dec_false
    fact2093) (dec_false fact2094) (dec_false fact2095) (dec_false fact2096) (dec_false fact2097)
    (dec_false fact2098) (dec_false fact2099) (dec_false fact2100) (dec_false fact2101) (dec_false
    fact2102) (dec_false fact2103) (dec_true fact2104) (dec_true fact2106) (dec_true fact2107)

/-- Existence of the indicated topological profile. -/
theorem existsRow1230 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533696 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension (WithTopology Bool ⊤))
    (OnePoint TopologyByExample.LongRay)), inferInstance, realises1230⟩
-- 100000010011111000000000000111: wedge(unit-interval, open-extension(hewitt-star-doubled-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1278 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))
    ∧ (CompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) := ⟨fact2108,
    fact2109, fact2110, fact2111, fact2112, fact2113, fact2114, fact2115, fact2116, fact2117,
    fact2118, fact2119, fact2120, fact2121, fact2122, fact2123, fact2125, fact2126, fact2124,
    fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2133, fact2134, fact2135,
    fact2136, fact2137⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1278 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) = (fun i ↦
    (939555969 : Nat).testBit i.val) :=
  Core.mk_realises 939555969 (dec_true fact2108) (dec_false fact2109) (dec_false fact2110)
    (dec_false fact2111) (dec_false fact2112) (dec_false fact2113) (dec_false fact2114) (dec_true
    fact2115) (dec_false fact2116) (dec_false fact2117) (dec_true fact2118) (dec_true fact2119)
    (dec_true fact2120) (dec_true fact2121) (dec_true fact2122) (dec_false fact2123) (dec_false
    fact2125) (dec_false fact2126) (dec_false fact2124) (dec_false fact2127) (dec_false fact2128)
    (dec_false fact2129) (dec_false fact2130) (dec_false fact2131) (dec_false fact2132) (dec_false
    fact2133) (dec_false fact2134) (dec_true fact2135) (dec_true fact2136) (dec_true fact2137)

/-- Existence of the indicated topological profile. -/
theorem existsRow1278 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939555969 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))), inferInstance, realises1278⟩
-- 000000010000011100000000000111: sum(finite-discrete, open-extension(interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1287 : (¬(T0Space ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(T25Space ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(RegularSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (NormalSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyNormalSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(PreconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (LocallyPathConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((Bool)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallySeparatedSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (CompactSpace ((Bool) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (ParacompactSpace ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) := ⟨fact2138, fact2139, fact2140, fact2141,
    fact2142, fact2143, fact2144, fact2145, fact2146, fact2147, fact2150, fact2151, fact2152,
    fact2153, fact2154, fact2155, fact2156, fact2158, fact2157, fact2159, fact2160, fact2161,
    fact2162, fact2163, fact2164, fact2165, fact2166, fact2167, fact2169, fact2170⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1287 : Core.studyRow ((Bool) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) = (fun i ↦ (939581568 : Nat).testBit i.val) :=
  Core.mk_realises 939581568 (dec_false fact2138) (dec_false fact2139) (dec_false fact2140)
    (dec_false fact2141) (dec_false fact2142) (dec_false fact2143) (dec_false fact2144) (dec_true
    fact2145) (dec_false fact2146) (dec_false fact2147) (dec_false fact2150) (dec_false fact2151)
    (dec_false fact2152) (dec_true fact2153) (dec_true fact2154) (dec_true fact2155) (dec_false
    fact2156) (dec_false fact2158) (dec_false fact2157) (dec_false fact2159) (dec_false fact2160)
    (dec_false fact2161) (dec_false fact2162) (dec_false fact2163) (dec_false fact2164) (dec_false
    fact2165) (dec_false fact2166) (dec_true fact2167) (dec_true fact2169) (dec_true fact2170)

/-- Existence of the indicated topological profile. -/
theorem existsRow1287 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581568 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))),
    inferInstance, realises1287⟩
-- 000001111100011100000000000111: sum(unit-interval, product(unit-interval, indiscrete-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1295 : (¬(T0Space ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧
    (¬(T1Space ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(T2Space
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(T25Space ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (RegularSpace ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤)))) ∧ (CompletelyRegularSpace ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤)))) ∧ (NormalSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤)))) ∧ (CompletelyNormalSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤)))) ∧ (PerfectlyNormalSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (LocallyConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤)))) ∧ (LocallyPathConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕ ((unitInterval) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(TotallyDisconnectedSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(TotallySeparatedSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    ((unitInterval) × (WithTopology (ℝ) ⊤)))) ∧ (CompactSpace ((unitInterval) ⊕ ((unitInterval) ×
    (WithTopology (ℝ) ⊤)))) ∧ (ParacompactSpace ((unitInterval) ⊕ ((unitInterval) × (WithTopology
    (ℝ) ⊤)))) := ⟨fact2172, fact2174, fact2176, fact2178, fact2180, fact2182, fact2184, fact2186,
    fact2188, fact2190, fact2192, fact2193, fact2194, fact2196, fact2198, fact2200, fact2201,
    fact2206, fact2207, fact2209, fact2211, fact2213, fact2215, fact2217, fact2219, fact2221,
    fact2223, fact2225, fact2227, fact2229⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1295 : Core.studyRow ((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))) =
    (fun i ↦ (939582432 : Nat).testBit i.val) :=
  Core.mk_realises 939582432 (dec_false fact2172) (dec_false fact2174) (dec_false fact2176)
    (dec_false fact2178) (dec_false fact2180) (dec_true fact2182) (dec_true fact2184) (dec_true
    fact2186) (dec_true fact2188) (dec_true fact2190) (dec_false fact2192) (dec_false fact2193)
    (dec_false fact2194) (dec_true fact2196) (dec_true fact2198) (dec_true fact2200) (dec_false
    fact2201) (dec_false fact2206) (dec_false fact2207) (dec_false fact2209) (dec_false fact2211)
    (dec_false fact2213) (dec_false fact2215) (dec_false fact2217) (dec_false fact2219) (dec_false
    fact2221) (dec_false fact2223) (dec_true fact2225) (dec_true fact2227) (dec_true fact2229)

/-- Existence of the indicated topological profile. -/
theorem existsRow1295 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939582432 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ ((unitInterval) × (WithTopology (ℝ) ⊤))), inferInstance, realises1295⟩
-- 000001111111111100000000000111: uniform-cone(indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1310 : (¬(T0Space (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone (WithTopology
    (ℝ) ⊤)))) ∧ (RegularSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ)
    ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone (WithTopology
    (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (WithTopology (ℝ) ⊤))) ∧ (CompactSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤))) := ⟨fact2230, fact2231,
    fact2232, fact2233, fact2234, fact2235, fact2236, fact2237, fact2239, fact2238, fact2241,
    fact2240, fact2242, fact2243, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249,
    fact2250, fact2251, fact2252, fact2253, fact2255, fact2254, fact2256, fact2257, fact2258,
    fact2259⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1310 : Core.studyRow (TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)) = (fun i
    ↦ (939589600 : Nat).testBit i.val) :=
  Core.mk_realises 939589600 (dec_false fact2230) (dec_false fact2231) (dec_false fact2232)
    (dec_false fact2233) (dec_false fact2234) (dec_true fact2235) (dec_true fact2236) (dec_true
    fact2237) (dec_true fact2239) (dec_true fact2238) (dec_true fact2241) (dec_true fact2240)
    (dec_true fact2242) (dec_true fact2243) (dec_true fact2244) (dec_true fact2245) (dec_false
    fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false fact2249) (dec_false fact2250)
    (dec_false fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false fact2255) (dec_false
    fact2254) (dec_false fact2256) (dec_true fact2257) (dec_true fact2258) (dec_true fact2259)

/-- Existence of the indicated topological profile. -/
theorem existsRow1310 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939589600 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (WithTopology (ℝ) ⊤)), inferInstance, realises1310⟩
-- 000000000011000000100000000111: wedge(opc-hewitt-condensed-comb, indiscrete-pair-open-extension)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1315 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) := ⟨fact2260, fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267,
    fact2268, fact2269, fact2270, fact2272, fact2277, fact2278, fact2279, fact2281, fact2283,
    fact2284, fact2286, fact2287, fact2289, fact2291, fact2293, fact2295, fact2296, fact2297,
    fact2299, fact2300, fact2301, fact2302⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1315 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))) = (fun i ↦ (939789312 : Nat).testBit i.val) :=
  Core.mk_realises 939789312 (dec_false fact2260) (dec_false fact2261) (dec_false fact2262)
    (dec_false fact2263) (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_false
    fact2267) (dec_false fact2268) (dec_false fact2269) (dec_true fact2270) (dec_true fact2272)
    (dec_false fact2277) (dec_false fact2278) (dec_false fact2279) (dec_false fact2281) (dec_false
    fact2283) (dec_false fact2284) (dec_true fact2286) (dec_false fact2287) (dec_false fact2289)
    (dec_false fact2291) (dec_false fact2293) (dec_false fact2295) (dec_false fact2296) (dec_false
    fact2297) (dec_false fact2299) (dec_true fact2300) (dec_true fact2301) (dec_true fact2302)

/-- Existence of the indicated topological profile. -/
theorem existsRow1315 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789312 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))), inferInstance, realises1315⟩
-- 000000010011000000100000000111: product(indiscrete-pair, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1318 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) ∧ (CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.IntegerBroom))) := ⟨fact2303, fact2304, fact2305, fact2306, fact2307,
    fact2308, fact2309, fact2310, fact2311, fact2312, fact2313, fact2314, fact2318, fact2319,
    fact2320, fact2321, fact2322, fact2323, fact2324, fact2325, fact2326, fact2327, fact2328,
    fact2329, fact2316, fact2330, fact2331, fact2332, fact2333, fact2334⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1318 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)) =
    (fun i ↦ (939789440 : Nat).testBit i.val) :=
  Core.mk_realises 939789440 (dec_false fact2303) (dec_false fact2304) (dec_false fact2305)
    (dec_false fact2306) (dec_false fact2307) (dec_false fact2308) (dec_false fact2309) (dec_true
    fact2310) (dec_false fact2311) (dec_false fact2312) (dec_true fact2313) (dec_true fact2314)
    (dec_false fact2318) (dec_false fact2319) (dec_false fact2320) (dec_false fact2321) (dec_false
    fact2322) (dec_false fact2323) (dec_true fact2324) (dec_false fact2325) (dec_false fact2326)
    (dec_false fact2327) (dec_false fact2328) (dec_false fact2329) (dec_false fact2316) (dec_false
    fact2330) (dec_false fact2331) (dec_true fact2332) (dec_true fact2333) (dec_true fact2334)

/-- Existence of the indicated topological profile. -/
theorem existsRow1318 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789440 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.IntegerBroom)), inferInstance, realises1318⟩
-- 100000010011000000100000000111: integer-broom

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1319 : (T0Space TopologyByExample.IntegerBroom) ∧ (¬(T1Space
    TopologyByExample.IntegerBroom)) ∧ (¬(T2Space TopologyByExample.IntegerBroom)) ∧ (¬(T25Space
    TopologyByExample.IntegerBroom)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.IntegerBroom)) ∧ (¬(RegularSpace TopologyByExample.IntegerBroom)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.IntegerBroom)) ∧ (NormalSpace
    TopologyByExample.IntegerBroom) ∧ (¬(CompletelyNormalSpace TopologyByExample.IntegerBroom)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.IntegerBroom)) ∧ (PreconnectedSpace
    TopologyByExample.IntegerBroom) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.IntegerBroom) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.IntegerBroom)) ∧ (¬(LocallyConnectedSpace TopologyByExample.IntegerBroom)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.IntegerBroom)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.IntegerBroom)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.IntegerBroom)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.IntegerBroom)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.IntegerBroom) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.IntegerBroom)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.IntegerBroom)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.IntegerBroom)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.IntegerBroom)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.IntegerBroom)) ∧ (¬(DiscreteTopology
    TopologyByExample.IntegerBroom)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.IntegerBroom)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.IntegerBroom)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.IntegerBroom) ∧ (CompactSpace TopologyByExample.IntegerBroom) ∧
    (ParacompactSpace TopologyByExample.IntegerBroom) := ⟨Shared02.fact538, Shared02.fact548,
    Shared02.fact550, Shared02.fact554, Shared02.fact537, Shared02.fact526, Shared02.fact527,
    Shared02.fact544, Shared02.fact524, Shared02.fact546, Shared02.fact530, Shared02.fact529,
    Shared02.fact518, Shared02.fact534, Shared02.fact541, Shared02.fact542, Shared02.fact516,
    Shared02.fact540, Shared02.fact536, Shared02.fact552, Shared02.fact551, Shared02.fact553,
    Shared02.fact555, Shared02.fact547, Shared02.fact535, Shared02.fact543, Shared02.fact523,
    Shared02.fact533, Shared02.fact522, Shared02.fact545⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1319 : Core.studyRow (TopologyByExample.IntegerBroom) = (fun i ↦ (939789441 :
    Nat).testBit i.val) :=
  Core.mk_realises 939789441 (dec_true Shared02.fact538) (dec_false Shared02.fact548) (dec_false
    Shared02.fact550) (dec_false Shared02.fact554) (dec_false Shared02.fact537) (dec_false
    Shared02.fact526) (dec_false Shared02.fact527) (dec_true Shared02.fact544) (dec_false
    Shared02.fact524) (dec_false Shared02.fact546) (dec_true Shared02.fact530) (dec_true
    Shared02.fact529) (dec_false Shared02.fact518) (dec_false Shared02.fact534) (dec_false
    Shared02.fact541) (dec_false Shared02.fact542) (dec_false Shared02.fact516) (dec_false
    Shared02.fact540) (dec_true Shared02.fact536) (dec_false Shared02.fact552) (dec_false
    Shared02.fact551) (dec_false Shared02.fact553) (dec_false Shared02.fact555) (dec_false
    Shared02.fact547) (dec_false Shared02.fact535) (dec_false Shared02.fact543) (dec_false
    Shared02.fact523) (dec_true Shared02.fact533) (dec_true Shared02.fact522) (dec_true
    Shared02.fact545)

/-- Existence of the indicated topological profile. -/
theorem existsRow1319 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789441 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IntegerBroom), inferInstance, realises1319⟩
-- 000000000011010000100000000111: wedge( opc-hewitt-condensed-bernstein-cone,
--   indiscrete-pair-open-extension)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1332 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) := ⟨fact2335, fact2336, fact2337, fact2338, fact2339, fact2340,
    fact2341, fact2342, fact2343, fact2344, fact2345, fact2346, fact2347, fact2348, fact2349,
    fact2350, fact2351, fact2352, fact2353, fact2354, fact2355, fact2356, fact2357, fact2358,
    fact2359, fact2360, fact2361, fact2362, fact2363, fact2364⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1332 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤))) = (fun i ↦ (939797504 : Nat).testBit i.val) :=
  Core.mk_realises 939797504 (dec_false fact2335) (dec_false fact2336) (dec_false fact2337)
    (dec_false fact2338) (dec_false fact2339) (dec_false fact2340) (dec_false fact2341) (dec_false
    fact2342) (dec_false fact2343) (dec_false fact2344) (dec_true fact2345) (dec_true fact2346)
    (dec_false fact2347) (dec_true fact2348) (dec_false fact2349) (dec_false fact2350) (dec_false
    fact2351) (dec_false fact2352) (dec_true fact2353) (dec_false fact2354) (dec_false fact2355)
    (dec_false fact2356) (dec_false fact2357) (dec_false fact2358) (dec_false fact2359) (dec_false
    fact2360) (dec_false fact2361) (dec_true fact2362) (dec_true fact2363) (dec_true fact2364)

/-- Existence of the indicated topological profile. -/
theorem existsRow1332 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797504 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))), inferInstance, realises1332⟩
-- 000000000011011000100000000111: closed-extension(uniform-cone(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1346 : (¬(T0Space (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(T25Space (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology
    Bool ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧ (CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedExtension (TopologyByExample.UniformCone
    (WithTopology Bool ⊤)))) := ⟨fact2366, fact2368, fact2369, fact2370, fact2371, fact2372,
    fact2373, fact2379, fact2383, fact2384, fact2386, fact2385, fact2387, fact2389, fact2388,
    fact2390, fact2394, fact2397, fact2375, fact2398, fact2399, fact2400, fact2401, fact2403,
    fact2404, fact2405, fact2406, fact2410, fact2412, fact2413⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1346 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.UniformCone (WithTopology Bool ⊤))) = (fun i ↦ (939813888 : Nat).testBit
    i.val) :=
  Core.mk_realises 939813888 (dec_false fact2366) (dec_false fact2368) (dec_false fact2369)
    (dec_false fact2370) (dec_false fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false
    fact2379) (dec_false fact2383) (dec_false fact2384) (dec_true fact2386) (dec_true fact2385)
    (dec_false fact2387) (dec_true fact2389) (dec_true fact2388) (dec_false fact2390) (dec_false
    fact2394) (dec_false fact2397) (dec_true fact2375) (dec_false fact2398) (dec_false fact2399)
    (dec_false fact2400) (dec_false fact2401) (dec_false fact2403) (dec_false fact2404) (dec_false
    fact2405) (dec_false fact2406) (dec_true fact2410) (dec_true fact2412) (dec_true fact2413)

/-- Existence of the indicated topological profile. -/
theorem existsRow1346 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939813888 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.UniformCone (WithTopology Bool ⊤))),
    inferInstance, realises1346⟩
-- 100000010011011000100000000111: closed-extension(integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1350 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))) ∧ (CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom))) := ⟨fact2414, fact2415,
    fact2416, fact2417, fact2418, fact2419, fact2420, fact2422, fact2426, fact2427, fact2429,
    fact2428, fact2430, fact2432, fact2431, fact2433, fact2434, fact2435, fact2436, fact2437,
    fact2438, fact2439, fact2440, fact2441, fact2442, fact2443, fact2445, fact2448, fact2449,
    fact2450⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1350 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (939814017 : Nat).testBit i.val) :=
  Core.mk_realises 939814017 (dec_true fact2414) (dec_false fact2415) (dec_false fact2416)
    (dec_false fact2417) (dec_false fact2418) (dec_false fact2419) (dec_false fact2420) (dec_true
    fact2422) (dec_false fact2426) (dec_false fact2427) (dec_true fact2429) (dec_true fact2428)
    (dec_false fact2430) (dec_true fact2432) (dec_true fact2431) (dec_false fact2433) (dec_false
    fact2434) (dec_false fact2435) (dec_true fact2436) (dec_false fact2437) (dec_false fact2438)
    (dec_false fact2439) (dec_false fact2440) (dec_false fact2441) (dec_false fact2442) (dec_false
    fact2443) (dec_false fact2445) (dec_true fact2448) (dec_true fact2449) (dec_true fact2450)

/-- Existence of the indicated topological profile. -/
theorem existsRow1350 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939814017 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.IntegerBroom)), inferInstance,
    realises1350⟩
-- 000000010011111000100000000111: open-extension(hewitt-star-indiscrete-loop)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1356 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop))) := ⟨fact2451, fact2452, fact2453, fact2454,
    fact2455, fact2456, fact2457, fact2458, fact2459, fact2460, fact2461, fact2462, fact2463,
    fact2464, fact2465, fact2466, fact2467, fact2468, fact2469, fact2470, fact2471, fact2472,
    fact2473, fact2474, fact2475, fact2476, fact2477, fact2479, fact2480, fact2481⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1356 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarIndiscreteLoop)) = (fun i ↦ (939818112 : Nat).testBit i.val) :=
  Core.mk_realises 939818112 (dec_false fact2451) (dec_false fact2452) (dec_false fact2453)
    (dec_false fact2454) (dec_false fact2455) (dec_false fact2456) (dec_false fact2457) (dec_true
    fact2458) (dec_false fact2459) (dec_false fact2460) (dec_true fact2461) (dec_true fact2462)
    (dec_true fact2463) (dec_true fact2464) (dec_true fact2465) (dec_false fact2466) (dec_false
    fact2467) (dec_false fact2468) (dec_true fact2469) (dec_false fact2470) (dec_false fact2471)
    (dec_false fact2472) (dec_false fact2473) (dec_false fact2474) (dec_false fact2475) (dec_false
    fact2476) (dec_false fact2477) (dec_true fact2479) (dec_true fact2480) (dec_true fact2481)

/-- Existence of the indicated topological profile. -/
theorem existsRow1356 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939818112 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.HewittStarIndiscreteLoop)), inferInstance,
    realises1356⟩
-- 000000010011111100100000000111: open-extension(interlocking-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1366 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))) := ⟨Shared01.fact694, Shared01.fact695,
    Shared01.fact696, Shared01.fact700, Shared01.fact678, Shared01.fact690, Shared01.fact673,
    Shared01.fact686, Shared01.fact672, Shared01.fact689, Shared01.fact674, Shared01.fact688,
    Shared01.fact666, Shared01.fact683, Shared01.fact684, Shared01.fact682, fact2482,
    Shared01.fact681, Shared01.fact693, Shared01.fact698, Shared01.fact697, Shared01.fact699,
    Shared01.fact701, Shared01.fact692, Shared01.fact677, Shared01.fact685, Shared01.fact668,
    Shared01.fact676, fact2168, Shared01.fact687⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1366 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)) = (fun i ↦ (939850880 : Nat).testBit i.val) :=
  Core.mk_realises 939850880 (dec_false Shared01.fact694) (dec_false Shared01.fact695) (dec_false
    Shared01.fact696) (dec_false Shared01.fact700) (dec_false Shared01.fact678) (dec_false
    Shared01.fact690) (dec_false Shared01.fact673) (dec_true Shared01.fact686) (dec_false
    Shared01.fact672) (dec_false Shared01.fact689) (dec_true Shared01.fact674) (dec_true
    Shared01.fact688) (dec_true Shared01.fact666) (dec_true Shared01.fact683) (dec_true
    Shared01.fact684) (dec_true Shared01.fact682) (dec_false fact2482) (dec_false Shared01.fact681)
    (dec_true Shared01.fact693) (dec_false Shared01.fact698) (dec_false Shared01.fact697)
    (dec_false Shared01.fact699) (dec_false Shared01.fact701) (dec_false Shared01.fact692)
    (dec_false Shared01.fact677) (dec_false Shared01.fact685) (dec_false Shared01.fact668)
    (dec_true Shared01.fact676) (dec_true fact2168) (dec_true Shared01.fact687)

/-- Existence of the indicated topological profile. -/
theorem existsRow1366 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939850880 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)), inferInstance,
    realises1366⟩
-- 000000011011111100100000000111: open-extension(indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1368 : (¬(T0Space (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension (WithTopology
    (ℝ) ⊤)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧
    (NormalSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ)
    ⊤))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ)
    ⊤))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ)
    ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension (WithTopology
    (ℝ) ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (WithTopology (ℝ) ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension (WithTopology
    (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (WithTopology (ℝ) ⊤))) ∧ (CompactSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)))
    ∧ (ParacompactSpace (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤))) := ⟨fact2483,
    fact2484, fact2485, fact2486, fact2487, fact2488, fact2489, fact2490, fact2491, fact2492,
    fact2493, fact2494, fact2495, fact2496, fact2497, fact2498, fact2500, fact2501, fact2502,
    fact2503, fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2512,
    fact2513, fact2514⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1368 : Core.studyRow (TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)) = (fun
    i ↦ (939851136 : Nat).testBit i.val) :=
  Core.mk_realises 939851136 (dec_false fact2483) (dec_false fact2484) (dec_false fact2485)
    (dec_false fact2486) (dec_false fact2487) (dec_false fact2488) (dec_false fact2489) (dec_true
    fact2490) (dec_true fact2491) (dec_false fact2492) (dec_true fact2493) (dec_true fact2494)
    (dec_true fact2495) (dec_true fact2496) (dec_true fact2497) (dec_true fact2498) (dec_false
    fact2500) (dec_false fact2501) (dec_true fact2502) (dec_false fact2503) (dec_false fact2504)
    (dec_false fact2505) (dec_false fact2506) (dec_false fact2507) (dec_false fact2508) (dec_false
    fact2509) (dec_false fact2510) (dec_true fact2512) (dec_true fact2513) (dec_true fact2514)

/-- Existence of the indicated topological profile. -/
theorem existsRow1368 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939851136 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (WithTopology (ℝ) ⊤)), inferInstance, realises1368⟩
-- 000000011011011010100000000111: indiscrete-pair-open-extension

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1370 : (¬(T0Space (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (NormalSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) := ⟨fact158, fact1818, fact1820,
    fact1822, fact1824, fact1826, fact1828, fact167, fact170, fact1830, fact174, fact2271,
    fact2276, fact181, fact2515, fact2280, fact2516, fact2091, fact2285, fact1834, fact2288,
    fact2290, fact2292, fact2294, fact2274, fact1841, fact2298, fact1845, fact2105, fact1848⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1370 : Core.studyRow (TopologyByExample.OpenExtension (WithTopology Bool ⊤)) =
    (fun i ↦ (939879808 : Nat).testBit i.val) :=
  Core.mk_realises 939879808 (dec_false fact158) (dec_false fact1818) (dec_false fact1820)
    (dec_false fact1822) (dec_false fact1824) (dec_false fact1826) (dec_false fact1828) (dec_true
    fact167) (dec_true fact170) (dec_false fact1830) (dec_true fact174) (dec_true fact2271)
    (dec_false fact2276) (dec_true fact181) (dec_true fact2515) (dec_false fact2280) (dec_true
    fact2516) (dec_false fact2091) (dec_true fact2285) (dec_false fact1834) (dec_false fact2288)
    (dec_false fact2290) (dec_false fact2292) (dec_false fact2294) (dec_false fact2274) (dec_false
    fact1841) (dec_false fact2298) (dec_true fact1845) (dec_true fact2105) (dec_true fact1848)

/-- Existence of the indicated topological profile. -/
theorem existsRow1370 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939879808 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (WithTopology Bool ⊤)), inferInstance, realises1370⟩
-- 000001111100011000000010000111: sum(indiscrete-pair, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1400 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T1Space
    ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool
    ⊤)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧
    (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧ (NormalSpace
    ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace ((WithTopology Bool
    ⊤) ⊕ (WithTopology Bool ⊤))) ∧ (PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕ (WithTopology
    Bool ⊤))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool
    ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕ (WithTopology
    Bool ⊤))) ∧ (CompactSpace ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤))) := ⟨fact2517, fact2518, fact2519, fact2520,
    fact2521, fact2522, fact2523, fact2524, fact2525, fact2526, fact2527, fact2528, fact2529,
    fact2530, fact2531, fact2532, fact2533, fact2534, fact2535, fact2536, fact2537, fact2538,
    fact2539, fact2540, fact2541, fact2542, fact2543, fact2544, fact2545, fact2546⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1400 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)) = (fun i ↦
    (943743968 : Nat).testBit i.val) :=
  Core.mk_realises 943743968 (dec_false fact2517) (dec_false fact2518) (dec_false fact2519)
    (dec_false fact2520) (dec_false fact2521) (dec_true fact2522) (dec_true fact2523) (dec_true
    fact2524) (dec_true fact2525) (dec_true fact2526) (dec_false fact2527) (dec_false fact2528)
    (dec_false fact2529) (dec_true fact2530) (dec_true fact2531) (dec_false fact2532) (dec_false
    fact2533) (dec_false fact2534) (dec_false fact2535) (dec_false fact2536) (dec_false fact2537)
    (dec_false fact2538) (dec_true fact2539) (dec_false fact2540) (dec_false fact2541) (dec_false
    fact2542) (dec_false fact2543) (dec_true fact2544) (dec_true fact2545) (dec_true fact2546)

/-- Existence of the indicated topological profile. -/
theorem existsRow1400 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (943743968 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (WithTopology Bool ⊤)), inferInstance, realises1400⟩
-- 000001111111011000100010000111: product(indiscrete-pair, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1402 : (¬(T0Space ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧ (¬(T1Space
    ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) × (WithTopology Bool
    ⊤)))) ∧ (RegularSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (CompletelyRegularSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧ (NormalSpace
    ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace ((WithTopology Bool
    ⊤) × (WithTopology Bool ⊤))) ∧ (PerfectlyNormalSpace ((WithTopology Bool ⊤) × (WithTopology
    Bool ⊤))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool
    ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (ZeroDimensionalSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) × (WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) × (WithTopology
    Bool ⊤))) ∧ (CompactSpace ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    ((WithTopology Bool ⊤) × (WithTopology Bool ⊤))) := ⟨fact2547, fact2548, fact2549, fact2550,
    fact2551, fact2552, fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2562,
    fact2563, fact2564, fact2566, fact2567, fact2568, fact2569, fact2570, fact2571, fact2572,
    fact2573, fact2574, fact2560, fact2575, fact2576, fact2577, fact2578, fact2579⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1402 : Core.studyRow ((WithTopology Bool ⊤) × (WithTopology Bool ⊤)) = (fun i ↦
    (944009184 : Nat).testBit i.val) :=
  Core.mk_realises 944009184 (dec_false fact2547) (dec_false fact2548) (dec_false fact2549)
    (dec_false fact2550) (dec_false fact2551) (dec_true fact2552) (dec_true fact2553) (dec_true
    fact2554) (dec_true fact2555) (dec_true fact2556) (dec_true fact2557) (dec_true fact2558)
    (dec_false fact2562) (dec_true fact2563) (dec_true fact2564) (dec_false fact2566) (dec_false
    fact2567) (dec_false fact2568) (dec_true fact2569) (dec_false fact2570) (dec_false fact2571)
    (dec_false fact2572) (dec_true fact2573) (dec_false fact2574) (dec_false fact2560) (dec_false
    fact2575) (dec_false fact2576) (dec_true fact2577) (dec_true fact2578) (dec_true fact2579)

/-- Existence of the indicated topological profile. -/
theorem existsRow1402 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (944009184 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (WithTopology Bool ⊤)), inferInstance, realises1402⟩
-- 000001111111111100100010000111: indiscrete-reals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1403 : (¬(T0Space (WithTopology (ℝ) ⊤))) ∧ (¬(T1Space (WithTopology (ℝ) ⊤))) ∧
    (¬(T2Space (WithTopology (ℝ) ⊤))) ∧ (¬(T25Space (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (WithTopology (ℝ) ⊤))) ∧ (RegularSpace
    (WithTopology (ℝ) ⊤)) ∧ (CompletelyRegularSpace (WithTopology (ℝ) ⊤)) ∧ (NormalSpace
    (WithTopology (ℝ) ⊤)) ∧ (CompletelyNormalSpace (WithTopology (ℝ) ⊤)) ∧ (PerfectlyNormalSpace
    (WithTopology (ℝ) ⊤)) ∧ (PreconnectedSpace (WithTopology (ℝ) ⊤)) ∧
    (TopologyByExample.PathPreconnectedSpace (WithTopology (ℝ) ⊤)) ∧
    (TopologyByExample.ArcConnectedSpace (WithTopology (ℝ) ⊤)) ∧ (LocallyConnectedSpace
    (WithTopology (ℝ) ⊤)) ∧ (LocallyPathConnectedSpace (WithTopology (ℝ) ⊤)) ∧
    (TopologyByExample.LocallyArcConnectedSpace (WithTopology (ℝ) ⊤)) ∧
    (¬(TopologyByExample.BiconnectedSpace (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.HasDispersionPoint (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.StronglyConnectedSpace (WithTopology (ℝ) ⊤)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (WithTopology (ℝ) ⊤))) ∧
    (¬(TotallyDisconnectedSpace (WithTopology (ℝ) ⊤))) ∧ (¬(TotallySeparatedSpace (WithTopology (ℝ)
    ⊤))) ∧ (ZeroDimensionalSpace (WithTopology (ℝ) ⊤)) ∧ (¬(TopologyByExample.ScatteredSpace
    (WithTopology (ℝ) ⊤))) ∧ (¬(DiscreteTopology (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologicalSpace.MetrizableSpace (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.CountablyMetacompactSpace (WithTopology (ℝ) ⊤)) ∧ (CompactSpace
    (WithTopology (ℝ) ⊤)) ∧ (ParacompactSpace (WithTopology (ℝ) ⊤)) := ⟨Shared02.fact1151,
    Shared02.fact1153, Shared02.fact1155, Shared02.fact1157, Shared02.fact1140, Shared02.fact1149,
    Shared02.fact1136, Shared02.fact1147, Shared02.fact1133, Shared02.fact1132, Shared00.fact439,
    Shared00.fact452, Shared02.fact871, Shared02.fact1143, Shared02.fact874, Shared02.fact873,
    fact2499, fact2580, Shared02.fact1139, Shared02.fact878, Shared00.fact458, Shared00.fact460,
    Shared02.fact1135, Shared00.fact455, Shared02.fact877, Shared00.fact433, Shared00.fact434,
    Shared00.fact442, Shared00.fact428, Shared00.fact451⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1403 : Core.studyRow (WithTopology (ℝ) ⊤) = (fun i ↦ (944046048 : Nat).testBit
    i.val) :=
  Core.mk_realises 944046048 (dec_false Shared02.fact1151) (dec_false Shared02.fact1153) (dec_false
    Shared02.fact1155) (dec_false Shared02.fact1157) (dec_false Shared02.fact1140) (dec_true
    Shared02.fact1149) (dec_true Shared02.fact1136) (dec_true Shared02.fact1147) (dec_true
    Shared02.fact1133) (dec_true Shared02.fact1132) (dec_true Shared00.fact439) (dec_true
    Shared00.fact452) (dec_true Shared02.fact871) (dec_true Shared02.fact1143) (dec_true
    Shared02.fact874) (dec_true Shared02.fact873) (dec_false fact2499) (dec_false fact2580)
    (dec_true Shared02.fact1139) (dec_false Shared02.fact878) (dec_false Shared00.fact458)
    (dec_false Shared00.fact460) (dec_true Shared02.fact1135) (dec_false Shared00.fact455)
    (dec_false Shared02.fact877) (dec_false Shared00.fact433) (dec_false Shared00.fact434)
    (dec_true Shared00.fact442) (dec_true Shared00.fact428) (dec_true Shared00.fact451)

/-- Existence of the indicated topological profile. -/
theorem existsRow1403 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (944046048 : Nat).testBit i.val) :=
  ⟨(WithTopology (ℝ) ⊤), inferInstance, realises1403⟩
-- 000001111111011010100010000111: indiscrete-three

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1404 : (¬(T0Space (WithTopology (Fin 3) ⊤))) ∧ (¬(T1Space (WithTopology (Fin 3)
    ⊤))) ∧ (¬(T2Space (WithTopology (Fin 3) ⊤))) ∧ (¬(T25Space (WithTopology (Fin 3) ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (WithTopology (Fin 3) ⊤))) ∧ (RegularSpace
    (WithTopology (Fin 3) ⊤)) ∧ (CompletelyRegularSpace (WithTopology (Fin 3) ⊤)) ∧ (NormalSpace
    (WithTopology (Fin 3) ⊤)) ∧ (CompletelyNormalSpace (WithTopology (Fin 3) ⊤)) ∧
    (PerfectlyNormalSpace (WithTopology (Fin 3) ⊤)) ∧ (PreconnectedSpace (WithTopology (Fin 3) ⊤))
    ∧ (TopologyByExample.PathPreconnectedSpace (WithTopology (Fin 3) ⊤)) ∧
    (¬(TopologyByExample.ArcConnectedSpace (WithTopology (Fin 3) ⊤))) ∧ (LocallyConnectedSpace
    (WithTopology (Fin 3) ⊤)) ∧ (LocallyPathConnectedSpace (WithTopology (Fin 3) ⊤)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (WithTopology (Fin 3) ⊤))) ∧
    (TopologyByExample.BiconnectedSpace (WithTopology (Fin 3) ⊤)) ∧
    (¬(TopologyByExample.HasDispersionPoint (WithTopology (Fin 3) ⊤))) ∧
    (TopologyByExample.StronglyConnectedSpace (WithTopology (Fin 3) ⊤)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (WithTopology (Fin 3) ⊤))) ∧
    (¬(TotallyDisconnectedSpace (WithTopology (Fin 3) ⊤))) ∧ (¬(TotallySeparatedSpace (WithTopology
    (Fin 3) ⊤))) ∧ (ZeroDimensionalSpace (WithTopology (Fin 3) ⊤)) ∧
    (¬(TopologyByExample.ScatteredSpace (WithTopology (Fin 3) ⊤))) ∧ (¬(DiscreteTopology
    (WithTopology (Fin 3) ⊤))) ∧ (¬(TopologicalSpace.MetrizableSpace (WithTopology (Fin 3) ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (WithTopology (Fin 3) ⊤))) ∧
    (TopologyByExample.CountablyMetacompactSpace (WithTopology (Fin 3) ⊤)) ∧ (CompactSpace
    (WithTopology (Fin 3) ⊤)) ∧ (ParacompactSpace (WithTopology (Fin 3) ⊤)) := ⟨fact2583, fact2584,
    fact2587, fact2588, fact2589, fact2592, fact2591, fact2594, fact2596, fact2595, fact2597,
    fact2598, fact2600, fact2602, fact2601, fact2603, fact2586, fact2604, fact2606, fact2608,
    fact2609, fact2610, fact2590, fact2611, fact2607, fact2612, fact2613, fact2615, fact2585,
    fact2616⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1404 : Core.studyRow (WithTopology (Fin 3) ⊤) = (fun i ↦ (944074720 : Nat).testBit
    i.val) :=
  Core.mk_realises 944074720 (dec_false fact2583) (dec_false fact2584) (dec_false fact2587)
    (dec_false fact2588) (dec_false fact2589) (dec_true fact2592) (dec_true fact2591) (dec_true
    fact2594) (dec_true fact2596) (dec_true fact2595) (dec_true fact2597) (dec_true fact2598)
    (dec_false fact2600) (dec_true fact2602) (dec_true fact2601) (dec_false fact2603) (dec_true
    fact2586) (dec_false fact2604) (dec_true fact2606) (dec_false fact2608) (dec_false fact2609)
    (dec_false fact2610) (dec_true fact2590) (dec_false fact2611) (dec_false fact2607) (dec_false
    fact2612) (dec_false fact2613) (dec_true fact2615) (dec_true fact2585) (dec_true fact2616)

/-- Existence of the indicated topological profile. -/
theorem existsRow1404 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (944074720 : Nat).testBit i.val) :=
  ⟨(WithTopology (Fin 3) ⊤), inferInstance, realises1404⟩
-- 000001111111011011100010000111: indiscrete-pair

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1405 : (¬(T0Space (WithTopology Bool ⊤))) ∧ (¬(T1Space (WithTopology Bool ⊤))) ∧
    (¬(T2Space (WithTopology Bool ⊤))) ∧ (¬(T25Space (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (WithTopology Bool ⊤))) ∧ (RegularSpace
    (WithTopology Bool ⊤)) ∧ (CompletelyRegularSpace (WithTopology Bool ⊤)) ∧ (NormalSpace
    (WithTopology Bool ⊤)) ∧ (CompletelyNormalSpace (WithTopology Bool ⊤)) ∧ (PerfectlyNormalSpace
    (WithTopology Bool ⊤)) ∧ (PreconnectedSpace (WithTopology Bool ⊤)) ∧
    (TopologyByExample.PathPreconnectedSpace (WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.ArcConnectedSpace (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace
    (WithTopology Bool ⊤)) ∧ (LocallyPathConnectedSpace (WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (WithTopology Bool ⊤))) ∧
    (TopologyByExample.BiconnectedSpace (WithTopology Bool ⊤)) ∧
    (TopologyByExample.HasDispersionPoint (WithTopology Bool ⊤)) ∧
    (TopologyByExample.StronglyConnectedSpace (WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (WithTopology Bool ⊤))) ∧
    (¬(TotallyDisconnectedSpace (WithTopology Bool ⊤))) ∧ (¬(TotallySeparatedSpace (WithTopology
    Bool ⊤))) ∧ (ZeroDimensionalSpace (WithTopology Bool ⊤)) ∧ (¬(TopologyByExample.ScatteredSpace
    (WithTopology Bool ⊤))) ∧ (¬(DiscreteTopology (WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.MetrizableSpace (WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (WithTopology Bool ⊤))) ∧
    (TopologyByExample.CountablyMetacompactSpace (WithTopology Bool ⊤)) ∧ (CompactSpace
    (WithTopology Bool ⊤)) ∧ (ParacompactSpace (WithTopology Bool ⊤)) := ⟨Shared03.fact598,
    Shared03.fact653, Shared03.fact636, Shared03.fact663, Shared03.fact625, Shared03.fact704,
    Shared03.fact681, Shared03.fact696, Shared03.fact676, Shared03.fact675, Shared03.fact615,
    Shared03.fact634, Shared03.fact635, Shared03.fact631, Shared03.fact630, Shared01.fact426,
    fact2618, fact2617, Shared03.fact624, Shared03.fact659, Shared03.fact657, Shared03.fact661,
    Shared03.fact680, Shared03.fact599, Shared03.fact656, Shared03.fact637, Shared03.fact600,
    Shared03.fact1180, Shared03.fact689, Shared01.fact428⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1405 : Core.studyRow (WithTopology Bool ⊤) = (fun i ↦ (944205792 : Nat).testBit
    i.val) :=
  Core.mk_realises 944205792 (dec_false Shared03.fact598) (dec_false Shared03.fact653) (dec_false
    Shared03.fact636) (dec_false Shared03.fact663) (dec_false Shared03.fact625) (dec_true
    Shared03.fact704) (dec_true Shared03.fact681) (dec_true Shared03.fact696) (dec_true
    Shared03.fact676) (dec_true Shared03.fact675) (dec_true Shared03.fact615) (dec_true
    Shared03.fact634) (dec_false Shared03.fact635) (dec_true Shared03.fact631) (dec_true
    Shared03.fact630) (dec_false Shared01.fact426) (dec_true fact2618) (dec_true fact2617)
    (dec_true Shared03.fact624) (dec_false Shared03.fact659) (dec_false Shared03.fact657)
    (dec_false Shared03.fact661) (dec_true Shared03.fact680) (dec_false Shared03.fact599)
    (dec_false Shared03.fact656) (dec_false Shared03.fact637) (dec_false Shared03.fact600)
    (dec_true Shared03.fact1180) (dec_true Shared03.fact689) (dec_true Shared01.fact428)

/-- Existence of the indicated topological profile. -/
theorem existsRow1405 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (944205792 : Nat).testBit i.val) :=
  ⟨(WithTopology Bool ⊤), inferInstance, realises1405⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard06
