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
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.Gao
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinNiemytzki
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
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
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard05.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness527 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)))) :=
    ⟨fact1477, fact1478, fact1479, fact1480, fact1481, fact1482, fact1483, fact1484, fact1485,
    fact1486, fact1487, fact1488, fact1489, fact1490, fact1491, fact1492, fact1493, fact1494,
    fact1495, fact1496, fact1497, fact1498, fact1499, fact1500, fact1502, fact1503, fact1504,
    fact1505, fact1506, fact1507⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises527 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134226976 : Nat).testBit i.val) :=
  Core.mk_realises 134226976 (dec_false fact1477) (dec_false fact1478) (dec_false fact1479)
    (dec_false fact1480) (dec_false fact1481) (dec_true fact1482) (dec_false fact1483) (dec_false
    fact1484) (dec_false fact1485) (dec_false fact1486) (dec_true fact1487) (dec_false fact1488)
    (dec_false fact1489) (dec_true fact1490) (dec_false fact1491) (dec_false fact1492) (dec_false
    fact1493) (dec_false fact1494) (dec_false fact1495) (dec_false fact1496) (dec_false fact1497)
    (dec_false fact1498) (dec_false fact1499) (dec_false fact1500) (dec_false fact1502) (dec_false
    fact1503) (dec_false fact1504) (dec_true fact1505) (dec_false fact1506) (dec_false fact1507)

/-- Existence of the indicated topological profile. -/
theorem existsRow527 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226976 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittBernsteinTPD.Space)),
    inferInstance, realises527⟩
-- 111101000010010000000000000100: wedge(unit-interval, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness528 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1508, fact1509, fact1510, fact1511,
    fact1512, fact1513, fact1514, fact1515, fact1516, fact1517, fact1518, fact1519, fact1520,
    fact1521, fact1522, fact1523, fact1524, fact1525, fact1526, fact1527, fact1528, fact1529,
    fact1530, fact1531, fact1532, fact1533, fact1534, fact1535, fact1536, fact1537⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises528 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134226991 : Nat).testBit i.val) :=
  Core.mk_realises 134226991 (dec_true fact1508) (dec_true fact1509) (dec_true fact1510) (dec_true
    fact1511) (dec_false fact1512) (dec_true fact1513) (dec_false fact1514) (dec_false fact1515)
    (dec_false fact1516) (dec_false fact1517) (dec_true fact1518) (dec_false fact1519) (dec_false
    fact1520) (dec_true fact1521) (dec_false fact1522) (dec_false fact1523) (dec_false fact1524)
    (dec_false fact1525) (dec_false fact1526) (dec_false fact1527) (dec_false fact1528) (dec_false
    fact1529) (dec_false fact1530) (dec_false fact1531) (dec_false fact1532) (dec_false fact1533)
    (dec_false fact1534) (dec_true fact1535) (dec_false fact1536) (dec_false fact1537)

/-- Existence of the indicated topological profile. -/
theorem existsRow528 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226991 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance, realises528⟩
-- 100000000011010000000000000100: wedge(half-disc, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness543 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) := ⟨fact1538, fact1539,
    fact1540, fact1541, fact1542, fact1543, fact1544, fact1545, fact1546, fact1547, fact1548,
    fact1549, fact1550, fact1551, fact1552, fact1553, fact1555, fact1556, fact1554, fact1557,
    fact1558, fact1559, fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566,
    fact1567⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises543 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))
    = (fun i ↦ (134228993 : Nat).testBit i.val) :=
  Core.mk_realises 134228993 (dec_true fact1538) (dec_false fact1539) (dec_false fact1540)
    (dec_false fact1541) (dec_false fact1542) (dec_false fact1543) (dec_false fact1544) (dec_false
    fact1545) (dec_false fact1546) (dec_false fact1547) (dec_true fact1548) (dec_true fact1549)
    (dec_false fact1550) (dec_true fact1551) (dec_false fact1552) (dec_false fact1553) (dec_false
    fact1555) (dec_false fact1556) (dec_false fact1554) (dec_false fact1557) (dec_false fact1558)
    (dec_false fact1559) (dec_false fact1560) (dec_false fact1561) (dec_false fact1562) (dec_false
    fact1563) (dec_false fact1564) (dec_true fact1565) (dec_false fact1566) (dec_false fact1567)

/-- Existence of the indicated topological profile. -/
theorem existsRow543 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134228993 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))), inferInstance, realises543⟩
-- 000001000011010000000000000100: indiscrete-tail-blowup(hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness545 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact1568, fact1569, fact1572, fact1573,
    fact1574, fact1575, fact1576, fact1577, fact1578, fact1579, fact1580, fact1570, fact1571,
    fact1581, fact1582, fact1583, fact1584, fact1585, fact1586, fact1587, fact1588, fact1589,
    fact1590, fact1591, fact1593, fact1594, fact1595, fact1596, fact1597, fact1598⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises545 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦ (134229024 : Nat).testBit i.val)
    :=
  Core.mk_realises 134229024 (dec_false fact1568) (dec_false fact1569) (dec_false fact1572)
    (dec_false fact1573) (dec_false fact1574) (dec_true fact1575) (dec_false fact1576) (dec_false
    fact1577) (dec_false fact1578) (dec_false fact1579) (dec_true fact1580) (dec_true fact1570)
    (dec_false fact1571) (dec_true fact1581) (dec_false fact1582) (dec_false fact1583) (dec_false
    fact1584) (dec_false fact1585) (dec_false fact1586) (dec_false fact1587) (dec_false fact1588)
    (dec_false fact1589) (dec_false fact1590) (dec_false fact1591) (dec_false fact1593) (dec_false
    fact1594) (dec_false fact1595) (dec_true fact1596) (dec_false fact1597) (dec_false fact1598)

/-- Existence of the indicated topological profile. -/
theorem existsRow545 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229024 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HewittCondensedBernsteinCone)),
    inferInstance, realises545⟩
-- 100000000011110000000000000100: wedge(half-disc, open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness555 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) := ⟨fact1599,
    fact1600, fact1601, fact1602, fact1603, fact1604, fact1605, fact1606, fact1607, fact1608,
    fact1609, fact1610, fact1611, fact1612, fact1613, fact1614, fact1616, fact1617, fact1615,
    fact1618, fact1619, fact1620, fact1621, fact1622, fact1623, fact1624, fact1625, fact1626,
    fact1627, fact1628⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises555 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (134233089 : Nat).testBit i.val) :=
  Core.mk_realises 134233089 (dec_true fact1599) (dec_false fact1600) (dec_false fact1601)
    (dec_false fact1602) (dec_false fact1603) (dec_false fact1604) (dec_false fact1605) (dec_false
    fact1606) (dec_false fact1607) (dec_false fact1608) (dec_true fact1609) (dec_true fact1610)
    (dec_true fact1611) (dec_true fact1612) (dec_false fact1613) (dec_false fact1614) (dec_false
    fact1616) (dec_false fact1617) (dec_false fact1615) (dec_false fact1618) (dec_false fact1619)
    (dec_false fact1620) (dec_false fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false
    fact1624) (dec_false fact1625) (dec_true fact1626) (dec_false fact1627) (dec_false fact1628)

/-- Existence of the indicated topological profile. -/
theorem existsRow555 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233089 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises555⟩
-- 000001000011110000000000000100: indiscrete-loop-blowup(hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness560 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact1629, fact1630, fact1631, fact1632,
    fact1633, fact1634, fact1635, fact1636, fact1637, fact1638, fact1639, fact1640, fact1641,
    fact1642, fact1643, fact1644, fact1645, fact1646, fact1647, fact1648, fact1649, fact1650,
    fact1651, fact1652, fact1654, fact1655, fact1656, fact1657, fact1658, fact1659⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises560 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦ (134233120 : Nat).testBit i.val)
    :=
  Core.mk_realises 134233120 (dec_false fact1629) (dec_false fact1630) (dec_false fact1631)
    (dec_false fact1632) (dec_false fact1633) (dec_true fact1634) (dec_false fact1635) (dec_false
    fact1636) (dec_false fact1637) (dec_false fact1638) (dec_true fact1639) (dec_true fact1640)
    (dec_true fact1641) (dec_true fact1642) (dec_false fact1643) (dec_false fact1644) (dec_false
    fact1645) (dec_false fact1646) (dec_false fact1647) (dec_false fact1648) (dec_false fact1649)
    (dec_false fact1650) (dec_false fact1651) (dec_false fact1652) (dec_false fact1654) (dec_false
    fact1655) (dec_false fact1656) (dec_true fact1657) (dec_false fact1658) (dec_false fact1659)

/-- Existence of the indicated topological profile. -/
theorem existsRow560 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233120 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HewittCondensedBernsteinCone)),
    inferInstance, realises560⟩
-- 111101000011110000000000000100: uniform-cone(hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness561 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact1660, fact1661, fact1662, fact1663,
    fact1664, fact1665, fact1666, fact1667, fact1668, fact1669, fact1671, fact1670, fact1672,
    fact1673, fact1674, fact1675, fact1676, fact1677, fact1678, fact1680, fact1683, fact1684,
    fact1685, fact1686, fact1682, fact1681, fact1687, fact1688, fact1689, fact1690⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises561 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134233135 : Nat).testBit i.val) :=
  Core.mk_realises 134233135 (dec_true fact1660) (dec_true fact1661) (dec_true fact1662) (dec_true
    fact1663) (dec_false fact1664) (dec_true fact1665) (dec_false fact1666) (dec_false fact1667)
    (dec_false fact1668) (dec_false fact1669) (dec_true fact1671) (dec_true fact1670) (dec_true
    fact1672) (dec_true fact1673) (dec_false fact1674) (dec_false fact1675) (dec_false fact1676)
    (dec_false fact1677) (dec_false fact1678) (dec_false fact1680) (dec_false fact1683) (dec_false
    fact1684) (dec_false fact1685) (dec_false fact1686) (dec_false fact1682) (dec_false fact1681)
    (dec_false fact1687) (dec_true fact1688) (dec_false fact1689) (dec_false fact1690)

/-- Existence of the indicated topological profile. -/
theorem existsRow561 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233135 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance,
    realises561⟩
-- 000000000000011000000000000100: sum(half-disc, indiscrete-loop-blowup(half-disc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness575 : (¬(T0Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧ (¬(T1Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(T2Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧ (¬(T25Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧ (¬(NormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(DiscreteTopology ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧ (¬(CompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))) := ⟨fact1692,
    fact1694, fact1698, fact1700, fact1702, fact1703, fact1704, fact1705, fact1706, fact1707,
    fact1709, fact1710, fact1711, fact1713, fact1714, fact1715, fact1716, fact1717, fact1718,
    fact1719, fact1720, fact1721, fact1722, fact1723, fact1724, fact1725, fact1726, fact1728,
    fact1729, fact1730⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises575 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))) = (fun i ↦ (134242304 :
    Nat).testBit i.val) :=
  Core.mk_realises 134242304 (dec_false fact1692) (dec_false fact1694) (dec_false fact1698)
    (dec_false fact1700) (dec_false fact1702) (dec_false fact1703) (dec_false fact1704) (dec_false
    fact1705) (dec_false fact1706) (dec_false fact1707) (dec_false fact1709) (dec_false fact1710)
    (dec_false fact1711) (dec_true fact1713) (dec_true fact1714) (dec_false fact1715) (dec_false
    fact1716) (dec_false fact1717) (dec_false fact1718) (dec_false fact1719) (dec_false fact1720)
    (dec_false fact1721) (dec_false fact1722) (dec_false fact1723) (dec_false fact1724) (dec_false
    fact1725) (dec_false fact1726) (dec_true fact1728) (dec_false fact1729) (dec_false fact1730)

/-- Existence of the indicated topological profile. -/
theorem existsRow575 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242304 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))), inferInstance, realises575⟩
-- 100000000000011000000000000100: sum(half-disc, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness576 : (T0Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))
    ∧ (¬(T1Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)))) := ⟨fact1731, fact1732, fact1733, fact1734, fact1735,
    fact1736, fact1737, fact1738, fact1739, fact1740, fact1741, fact1742, fact1743, fact1744,
    fact1745, fact1746, fact1747, fact1748, fact1749, fact1750, fact1751, fact1752, fact1753,
    fact1754, fact1755, fact1756, fact1757, fact1758, fact1759, fact1760⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises576 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (134242305 : Nat).testBit i.val) :=
  Core.mk_realises 134242305 (dec_true fact1731) (dec_false fact1732) (dec_false fact1733)
    (dec_false fact1734) (dec_false fact1735) (dec_false fact1736) (dec_false fact1737) (dec_false
    fact1738) (dec_false fact1739) (dec_false fact1740) (dec_false fact1741) (dec_false fact1742)
    (dec_false fact1743) (dec_true fact1744) (dec_true fact1745) (dec_false fact1746) (dec_false
    fact1747) (dec_false fact1748) (dec_false fact1749) (dec_false fact1750) (dec_false fact1751)
    (dec_false fact1752) (dec_false fact1753) (dec_false fact1754) (dec_false fact1755) (dec_false
    fact1756) (dec_false fact1757) (dec_true fact1758) (dec_false fact1759) (dec_false fact1760)

/-- Existence of the indicated topological profile. -/
theorem existsRow576 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242305 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.KhalimskyLine)), inferInstance, realises576⟩
-- 110000000000011000000000000100: sum(hewitt-star-doubled-circle, hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness577 : (T0Space ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (T1Space
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle))) ∧
    (¬(T2Space ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T25Space
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittStarDoubledCircle)
    ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle))) ∧
    (¬(CompactSpace ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle))))
    := ⟨fact1761, fact1762, fact1763, fact1764, fact1765, fact1766, fact1767, fact1768, fact1769,
    fact1770, fact1771, fact1772, fact1773, fact1774, fact1775, fact1776, fact1777, fact1779,
    fact1780, fact1778, fact1781, fact1782, fact1783, fact1784, fact1785, fact1786, fact1787,
    fact1788, fact1789, fact1790⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises577 : Core.studyRow ((TopologyByExample.HewittStarDoubledCircle) ⊕
    (TopologyByExample.HewittStarDoubledCircle)) = (fun i ↦ (134242307 : Nat).testBit i.val) :=
  Core.mk_realises 134242307 (dec_true fact1761) (dec_true fact1762) (dec_false fact1763)
    (dec_false fact1764) (dec_false fact1765) (dec_false fact1766) (dec_false fact1767) (dec_false
    fact1768) (dec_false fact1769) (dec_false fact1770) (dec_false fact1771) (dec_false fact1772)
    (dec_false fact1773) (dec_true fact1774) (dec_true fact1775) (dec_false fact1776) (dec_false
    fact1777) (dec_false fact1779) (dec_false fact1780) (dec_false fact1778) (dec_false fact1781)
    (dec_false fact1782) (dec_false fact1783) (dec_false fact1784) (dec_false fact1785) (dec_false
    fact1786) (dec_false fact1787) (dec_true fact1788) (dec_false fact1789) (dec_false fact1790)

/-- Existence of the indicated topological profile. -/
theorem existsRow577 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242307 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittStarDoubledCircle) ⊕ (TopologyByExample.HewittStarDoubledCircle)),
    inferInstance, realises577⟩
-- 000000000011011000000000000100: indiscrete-tail-blowup(half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness587 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)))) := ⟨fact1791, fact1792,
    fact1795, fact1796, fact1797, fact1798, fact1799, fact1800, fact1801, fact1802, fact1803,
    fact1793, fact1794, fact1804, fact1805, fact1806, fact1807, fact1808, fact1809, fact1810,
    fact1811, fact1812, fact1813, fact1814, fact1816, fact1817, fact1818, fact1819, fact1820,
    fact1821⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises587 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.HalfDisc)) = (fun i ↦ (134245376 : Nat).testBit i.val) :=
  Core.mk_realises 134245376 (dec_false fact1791) (dec_false fact1792) (dec_false fact1795)
    (dec_false fact1796) (dec_false fact1797) (dec_false fact1798) (dec_false fact1799) (dec_false
    fact1800) (dec_false fact1801) (dec_false fact1802) (dec_true fact1803) (dec_true fact1793)
    (dec_false fact1794) (dec_true fact1804) (dec_true fact1805) (dec_false fact1806) (dec_false
    fact1807) (dec_false fact1808) (dec_false fact1809) (dec_false fact1810) (dec_false fact1811)
    (dec_false fact1812) (dec_false fact1813) (dec_false fact1814) (dec_false fact1816) (dec_false
    fact1817) (dec_false fact1818) (dec_true fact1819) (dec_false fact1820) (dec_false fact1821)

/-- Existence of the indicated topological profile. -/
theorem existsRow587 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245376 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.HalfDisc)), inferInstance,
    realises587⟩
-- 000000000011111000000000000100: indiscrete-loop-blowup(half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness599 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)))) := ⟨fact1691, fact1693,
    fact1697, fact1699, fact1701, fact1822, fact1823, fact1824, fact1825, fact1826, fact1827,
    fact1828, fact1829, fact1712, fact1695, fact1696, fact1830, fact1831, fact1832, fact1833,
    fact1834, fact1835, fact1836, fact1837, fact1839, fact1840, fact1841, fact1727, fact1842,
    fact1843⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises599 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.HalfDisc)) = (fun i ↦ (134249472 : Nat).testBit i.val) :=
  Core.mk_realises 134249472 (dec_false fact1691) (dec_false fact1693) (dec_false fact1697)
    (dec_false fact1699) (dec_false fact1701) (dec_false fact1822) (dec_false fact1823) (dec_false
    fact1824) (dec_false fact1825) (dec_false fact1826) (dec_true fact1827) (dec_true fact1828)
    (dec_true fact1829) (dec_true fact1712) (dec_true fact1695) (dec_false fact1696) (dec_false
    fact1830) (dec_false fact1831) (dec_false fact1832) (dec_false fact1833) (dec_false fact1834)
    (dec_false fact1835) (dec_false fact1836) (dec_false fact1837) (dec_false fact1839) (dec_false
    fact1840) (dec_false fact1841) (dec_true fact1727) (dec_false fact1842) (dec_false fact1843)

/-- Existence of the indicated topological profile. -/
theorem existsRow599 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249472 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.HalfDisc)), inferInstance,
    realises599⟩
-- 100000000011111000000000000100: wedge(half-disc, open-extension(hewitt-star-doubled-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness600 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) := ⟨fact1844,
    fact1845, fact1846, fact1847, fact1848, fact1849, fact1850, fact1851, fact1852, fact1853,
    fact1854, fact1855, fact1856, fact1857, fact1858, fact1859, fact1861, fact1862, fact1860,
    fact1863, fact1864, fact1865, fact1866, fact1867, fact1868, fact1869, fact1870, fact1871,
    fact1872, fact1873⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises600 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) = (fun i ↦ (134249473 : Nat).testBit i.val) :=
  Core.mk_realises 134249473 (dec_true fact1844) (dec_false fact1845) (dec_false fact1846)
    (dec_false fact1847) (dec_false fact1848) (dec_false fact1849) (dec_false fact1850) (dec_false
    fact1851) (dec_false fact1852) (dec_false fact1853) (dec_true fact1854) (dec_true fact1855)
    (dec_true fact1856) (dec_true fact1857) (dec_true fact1858) (dec_false fact1859) (dec_false
    fact1861) (dec_false fact1862) (dec_false fact1860) (dec_false fact1863) (dec_false fact1864)
    (dec_false fact1865) (dec_false fact1866) (dec_false fact1867) (dec_false fact1868) (dec_false
    fact1869) (dec_false fact1870) (dec_true fact1871) (dec_false fact1872) (dec_false fact1873)

/-- Existence of the indicated topological profile. -/
theorem existsRow600 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249473 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))), inferInstance,
    realises600⟩
-- 100000010011111000000000000100: wedge(long-line, open-extension(hewitt-star-doubled-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness605 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))))) := ⟨fact1874,
    fact1875, fact1876, fact1877, fact1878, fact1879, fact1880, fact1881, fact1882, fact1883,
    fact1884, fact1885, fact1886, fact1887, fact1888, fact1889, fact1892, fact1893, fact1894,
    fact1895, fact1896, fact1897, fact1898, fact1899, fact1900, fact1901, fact1902, fact1903,
    fact1904, fact1905⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises605 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) = (fun i ↦ (134249601 : Nat).testBit i.val) :=
  Core.mk_realises 134249601 (dec_true fact1874) (dec_false fact1875) (dec_false fact1876)
    (dec_false fact1877) (dec_false fact1878) (dec_false fact1879) (dec_false fact1880) (dec_true
    fact1881) (dec_false fact1882) (dec_false fact1883) (dec_true fact1884) (dec_true fact1885)
    (dec_true fact1886) (dec_true fact1887) (dec_true fact1888) (dec_false fact1889) (dec_false
    fact1892) (dec_false fact1893) (dec_false fact1894) (dec_false fact1895) (dec_false fact1896)
    (dec_false fact1897) (dec_false fact1898) (dec_false fact1899) (dec_false fact1900) (dec_false
    fact1901) (dec_false fact1902) (dec_true fact1903) (dec_false fact1904) (dec_false fact1905)

/-- Existence of the indicated topological profile. -/
theorem existsRow605 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249601 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))), inferInstance,
    realises605⟩
-- 000000000000011100000000000100: sum(double-pointed-reals, half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness611 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤)
    ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (LocallyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc))) ∧ (LocallyPathConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HalfDisc)))) := ⟨fact1906, fact1907, fact1908, fact1909, fact1910, fact1911,
    fact1912, fact1913, fact1914, fact1915, fact1916, fact1917, fact1918, fact1919, fact1920,
    fact1921, fact1922, fact1924, fact1925, fact1926, fact1927, fact1928, fact1929, fact1930,
    fact1931, fact1932, fact1933, fact1934, fact1935, fact1936⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises611 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)) =
    (fun i ↦ (134275072 : Nat).testBit i.val) :=
  Core.mk_realises 134275072 (dec_false fact1906) (dec_false fact1907) (dec_false fact1908)
    (dec_false fact1909) (dec_false fact1910) (dec_false fact1911) (dec_false fact1912) (dec_false
    fact1913) (dec_false fact1914) (dec_false fact1915) (dec_false fact1916) (dec_false fact1917)
    (dec_false fact1918) (dec_true fact1919) (dec_true fact1920) (dec_true fact1921) (dec_false
    fact1922) (dec_false fact1924) (dec_false fact1925) (dec_false fact1926) (dec_false fact1927)
    (dec_false fact1928) (dec_false fact1929) (dec_false fact1930) (dec_false fact1931) (dec_false
    fact1932) (dec_false fact1933) (dec_true fact1934) (dec_false fact1935) (dec_false fact1936)

/-- Existence of the indicated topological profile. -/
theorem existsRow611 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275072 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HalfDisc)), inferInstance, realises611⟩
-- 100000000000011100000000000100: sum(half-disc, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness612 : (T0Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HalfDisc)
    ⊕ (TopologyByExample.OverlappingInterval)))) := ⟨fact1937, fact1938, fact1939, fact1940,
    fact1941, fact1942, fact1943, fact1944, fact1945, fact1946, fact1948, fact1949, fact1950,
    fact1951, fact1952, fact1953, fact1954, fact1955, fact1956, fact1957, fact1958, fact1959,
    fact1960, fact1961, fact1962, fact1963, fact1964, fact1965, fact1966, fact1967⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises612 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (134275073 : Nat).testBit i.val) :=
  Core.mk_realises 134275073 (dec_true fact1937) (dec_false fact1938) (dec_false fact1939)
    (dec_false fact1940) (dec_false fact1941) (dec_false fact1942) (dec_false fact1943) (dec_false
    fact1944) (dec_false fact1945) (dec_false fact1946) (dec_false fact1948) (dec_false fact1949)
    (dec_false fact1950) (dec_true fact1951) (dec_true fact1952) (dec_true fact1953) (dec_false
    fact1954) (dec_false fact1955) (dec_false fact1956) (dec_false fact1957) (dec_false fact1958)
    (dec_false fact1959) (dec_false fact1960) (dec_false fact1961) (dec_false fact1962) (dec_false
    fact1963) (dec_false fact1964) (dec_true fact1965) (dec_false fact1966) (dec_false fact1967)

/-- Existence of the indicated topological profile. -/
theorem existsRow612 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275073 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.OverlappingInterval)), inferInstance,
    realises612⟩
-- 111110000000011100000000000100: sum(half-disc, half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness616 : (T0Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧
    (T1Space ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧ (T2Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧ (T25Space
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc))) ∧ (¬(RegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(NormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (LocallyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HalfDisc) ⊕
    (TopologyByExample.HalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))) ∧ (¬(CompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)))) := ⟨fact1968, fact1969,
    fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1976, fact1977, fact1978,
    fact1979, fact1980, fact1981, fact1982, fact1983, fact1984, fact1986, fact1987, fact1985,
    fact1988, fact1989, fact1990, fact1991, fact1992, fact1993, fact1994, fact1995, fact1996,
    fact1997⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises616 : Core.studyRow ((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc))
    = (fun i ↦ (134275103 : Nat).testBit i.val) :=
  Core.mk_realises 134275103 (dec_true fact1968) (dec_true fact1969) (dec_true fact1970) (dec_true
    fact1971) (dec_true fact1972) (dec_false fact1973) (dec_false fact1974) (dec_false fact1975)
    (dec_false fact1976) (dec_false fact1977) (dec_false fact1978) (dec_false fact1979) (dec_false
    fact1980) (dec_true fact1981) (dec_true fact1982) (dec_true fact1983) (dec_false fact1984)
    (dec_false fact1986) (dec_false fact1987) (dec_false fact1985) (dec_false fact1988) (dec_false
    fact1989) (dec_false fact1990) (dec_false fact1991) (dec_false fact1992) (dec_false fact1993)
    (dec_false fact1994) (dec_true fact1995) (dec_false fact1996) (dec_false fact1997)

/-- Existence of the indicated topological profile. -/
theorem existsRow616 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275103 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HalfDisc) ⊕ (TopologyByExample.HalfDisc)), inferInstance, realises616⟩
-- 000001000000011100000000000100: sum(double-pointed-reals, hewitt-condensed-bernstein-niemytzki)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness617 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(T1Space ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(PerfectlyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (LocallyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(DiscreteTopology ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (¬(CompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) := ⟨fact1998, fact1999,
    fact2000, fact2001, fact2002, fact2004, fact2012, fact2018, fact2020, fact2022, fact2024,
    fact2025, fact2026, fact2029, fact2030, fact2032, fact2033, fact2035, fact2036, fact2037,
    fact2038, fact2039, fact2040, fact2041, fact2042, fact2043, fact2044, fact2046, fact2047,
    fact2049⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises617 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) = (fun i ↦ (134275104 :
    Nat).testBit i.val) :=
  Core.mk_realises 134275104 (dec_false fact1998) (dec_false fact1999) (dec_false fact2000)
    (dec_false fact2001) (dec_false fact2002) (dec_true fact2004) (dec_false fact2012) (dec_false
    fact2018) (dec_false fact2020) (dec_false fact2022) (dec_false fact2024) (dec_false fact2025)
    (dec_false fact2026) (dec_true fact2029) (dec_true fact2030) (dec_true fact2032) (dec_false
    fact2033) (dec_false fact2035) (dec_false fact2036) (dec_false fact2037) (dec_false fact2038)
    (dec_false fact2039) (dec_false fact2040) (dec_false fact2041) (dec_false fact2042) (dec_false
    fact2043) (dec_false fact2044) (dec_true fact2046) (dec_false fact2047) (dec_false fact2049)

/-- Existence of the indicated topological profile. -/
theorem existsRow617 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275104 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)),
    inferInstance, realises617⟩
-- 111101000000011100000000000100: sum( hewitt-condensed-bernstein-niemytzki,
--   hewitt-condensed-bernstein-niemytzki)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness618 : (T0Space ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T1Space
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T2Space
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T25Space
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (RegularSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) := ⟨fact2050, fact2051,
    fact2052, fact2054, fact2055, fact2056, fact2057, fact2058, fact2059, fact2060, fact2061,
    fact2062, fact2063, fact2064, fact2065, fact2066, fact2067, fact2072, fact2073, fact2071,
    fact2075, fact2077, fact2079, fact2081, fact2082, fact2085, fact2087, fact2088, fact2091,
    fact2092⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises618 : Core.studyRow ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) = (fun i ↦ (134275119 :
    Nat).testBit i.val) :=
  Core.mk_realises 134275119 (dec_true fact2050) (dec_true fact2051) (dec_true fact2052) (dec_true
    fact2054) (dec_false fact2055) (dec_true fact2056) (dec_false fact2057) (dec_false fact2058)
    (dec_false fact2059) (dec_false fact2060) (dec_false fact2061) (dec_false fact2062) (dec_false
    fact2063) (dec_true fact2064) (dec_true fact2065) (dec_true fact2066) (dec_false fact2067)
    (dec_false fact2072) (dec_false fact2073) (dec_false fact2071) (dec_false fact2075) (dec_false
    fact2077) (dec_false fact2079) (dec_false fact2081) (dec_false fact2082) (dec_false fact2085)
    (dec_false fact2087) (dec_true fact2088) (dec_false fact2091) (dec_false fact2092)

/-- Existence of the indicated topological profile. -/
theorem existsRow618 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275119 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ⊕
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)), inferInstance, realises618⟩
-- 100000000011111100000000000100: wedge(half-disc, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness636 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)))) := ⟨fact2093, fact2094, fact2095, fact2096,
    fact2097, fact2098, fact2099, fact2100, fact2101, fact2102, fact2103, fact2104, fact2105,
    fact2106, fact2107, fact2108, fact2110, fact2111, fact2109, fact2112, fact2113, fact2114,
    fact2115, fact2116, fact2117, fact2118, fact2119, fact2120, fact2121, fact2122⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises636 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HalfDisc) (TopologyByExample.OverlappingInterval)) = (fun i ↦ (134282241 :
    Nat).testBit i.val) :=
  Core.mk_realises 134282241 (dec_true fact2093) (dec_false fact2094) (dec_false fact2095)
    (dec_false fact2096) (dec_false fact2097) (dec_false fact2098) (dec_false fact2099) (dec_false
    fact2100) (dec_false fact2101) (dec_false fact2102) (dec_true fact2103) (dec_true fact2104)
    (dec_true fact2105) (dec_true fact2106) (dec_true fact2107) (dec_true fact2108) (dec_false
    fact2110) (dec_false fact2111) (dec_false fact2109) (dec_false fact2112) (dec_false fact2113)
    (dec_false fact2114) (dec_false fact2115) (dec_false fact2116) (dec_false fact2117) (dec_false
    fact2118) (dec_false fact2119) (dec_true fact2120) (dec_false fact2121) (dec_false fact2122)

/-- Existence of the indicated topological profile. -/
theorem existsRow636 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282241 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HalfDisc)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises636⟩
-- 111110000011111100000000000100: half-disc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness640 : (T0Space TopologyByExample.HalfDisc) ∧ (T1Space TopologyByExample.HalfDisc) ∧
    (T2Space TopologyByExample.HalfDisc) ∧ (T25Space TopologyByExample.HalfDisc) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.HalfDisc) ∧ (¬(RegularSpace
    TopologyByExample.HalfDisc)) ∧ (¬(CompletelyRegularSpace TopologyByExample.HalfDisc)) ∧
    (¬(NormalSpace TopologyByExample.HalfDisc)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HalfDisc)) ∧ (¬(PerfectlyNormalSpace TopologyByExample.HalfDisc)) ∧
    (PreconnectedSpace TopologyByExample.HalfDisc) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HalfDisc) ∧ (TopologyByExample.ArcConnectedSpace TopologyByExample.HalfDisc)
    ∧ (LocallyConnectedSpace TopologyByExample.HalfDisc) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HalfDisc) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HalfDisc) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HalfDisc)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HalfDisc)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HalfDisc)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HalfDisc)) ∧ (¬(TotallyDisconnectedSpace TopologyByExample.HalfDisc)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.HalfDisc)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HalfDisc)) ∧ (¬(TopologyByExample.ScatteredSpace TopologyByExample.HalfDisc))
    ∧ (¬(DiscreteTopology TopologyByExample.HalfDisc)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HalfDisc)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HalfDisc)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HalfDisc) ∧ (¬(CompactSpace TopologyByExample.HalfDisc)) ∧
    (¬(ParacompactSpace TopologyByExample.HalfDisc)) := ⟨Shared03.fact182, Shared03.fact173,
    Shared03.fact152, Shared03.fact151, Shared03.fact150, Shared03.fact162, Shared03.fact168,
    Shared03.fact166, Shared03.fact167, Shared03.fact180, Shared03.fact169, Shared03.fact153,
    Shared03.fact154, Shared03.fact178, Shared03.fact177, Shared03.fact176, Shared03.fact157,
    fact501, Shared03.fact156, Shared03.fact184, Shared03.fact183, Shared03.fact185,
    Shared03.fact186, Shared03.fact181, Shared03.fact172, Shared03.fact163, Shared03.fact164,
    Shared03.fact170, Shared03.fact160, Shared03.fact179⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises640 : Core.studyRow (TopologyByExample.HalfDisc) = (fun i ↦ (134282271 :
    Nat).testBit i.val) :=
  Core.mk_realises 134282271 (dec_true Shared03.fact182) (dec_true Shared03.fact173) (dec_true
    Shared03.fact152) (dec_true Shared03.fact151) (dec_true Shared03.fact150) (dec_false
    Shared03.fact162) (dec_false Shared03.fact168) (dec_false Shared03.fact166) (dec_false
    Shared03.fact167) (dec_false Shared03.fact180) (dec_true Shared03.fact169) (dec_true
    Shared03.fact153) (dec_true Shared03.fact154) (dec_true Shared03.fact178) (dec_true
    Shared03.fact177) (dec_true Shared03.fact176) (dec_false Shared03.fact157) (dec_false fact501)
    (dec_false Shared03.fact156) (dec_false Shared03.fact184) (dec_false Shared03.fact183)
    (dec_false Shared03.fact185) (dec_false Shared03.fact186) (dec_false Shared03.fact181)
    (dec_false Shared03.fact172) (dec_false Shared03.fact163) (dec_false Shared03.fact164)
    (dec_true Shared03.fact170) (dec_false Shared03.fact160) (dec_false Shared03.fact179)

/-- Existence of the indicated topological profile. -/
theorem existsRow640 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282271 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HalfDisc), inferInstance, realises640⟩
-- 111101000011111100000000000100: uniform-cone(hewitt-condensed-bernstein-niemytzki)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness642 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T1Space
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T25Space
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) := ⟨fact2123, fact2124,
    fact2125, fact2126, fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2134,
    fact2133, fact2135, fact2136, fact2137, fact2138, fact2139, fact2140, fact2141, fact2144,
    fact2145, fact2146, fact2147, fact2148, fact2143, fact2142, fact2149, fact2150, fact2151,
    fact2152⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises642 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) = (fun i ↦ (134282287 :
    Nat).testBit i.val) :=
  Core.mk_realises 134282287 (dec_true fact2123) (dec_true fact2124) (dec_true fact2125) (dec_true
    fact2126) (dec_false fact2127) (dec_true fact2128) (dec_false fact2129) (dec_false fact2130)
    (dec_false fact2131) (dec_false fact2132) (dec_true fact2134) (dec_true fact2133) (dec_true
    fact2135) (dec_true fact2136) (dec_true fact2137) (dec_true fact2138) (dec_false fact2139)
    (dec_false fact2140) (dec_false fact2141) (dec_false fact2144) (dec_false fact2145) (dec_false
    fact2146) (dec_false fact2147) (dec_false fact2148) (dec_false fact2143) (dec_false fact2142)
    (dec_false fact2149) (dec_true fact2150) (dec_false fact2151) (dec_false fact2152)

/-- Existence of the indicated topological profile. -/
theorem existsRow642 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282287 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)),
    inferInstance, realises642⟩
-- 111000000010000000100000000100: wedge(kirch-space, hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness662 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)))) := ⟨fact2153, fact2154, fact2155, fact2156,
    fact2157, fact2158, fact2159, fact2160, fact2161, fact2162, fact2163, fact2164, fact2165,
    fact2166, fact2167, fact2168, fact2170, fact2171, fact2172, fact2173, fact2174, fact2175,
    fact2176, fact2177, fact2178, fact2179, fact2180, fact2181, fact2182, fact2183⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises662 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedComb)) = (fun i ↦ (134480903 :
    Nat).testBit i.val) :=
  Core.mk_realises 134480903 (dec_true fact2153) (dec_true fact2154) (dec_true fact2155) (dec_false
    fact2156) (dec_false fact2157) (dec_false fact2158) (dec_false fact2159) (dec_false fact2160)
    (dec_false fact2161) (dec_false fact2162) (dec_true fact2163) (dec_false fact2164) (dec_false
    fact2165) (dec_false fact2166) (dec_false fact2167) (dec_false fact2168) (dec_false fact2170)
    (dec_false fact2171) (dec_true fact2172) (dec_false fact2173) (dec_false fact2174) (dec_false
    fact2175) (dec_false fact2176) (dec_false fact2177) (dec_false fact2178) (dec_false fact2179)
    (dec_false fact2180) (dec_true fact2181) (dec_false fact2182) (dec_false fact2183)

/-- Existence of the indicated topological profile. -/
theorem existsRow662 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480903 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedComb)), inferInstance, realises662⟩
-- 111101000010000000100000000100: wedge(hewitt-bernstein-tpd, hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness665 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb)))) :=
    ⟨fact2184, fact2185, fact2186, fact2187, fact2188, fact2189, fact2190, fact2191, fact2192,
    fact2193, fact2194, fact2195, fact2196, fact2197, fact2198, fact2199, fact2200, fact2201,
    fact2202, fact2203, fact2204, fact2205, fact2206, fact2207, fact2208, fact2209, fact2210,
    fact2211, fact2212, fact2213⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises665 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedComb)) = (fun i
    ↦ (134480943 : Nat).testBit i.val) :=
  Core.mk_realises 134480943 (dec_true fact2184) (dec_true fact2185) (dec_true fact2186) (dec_true
    fact2187) (dec_false fact2188) (dec_true fact2189) (dec_false fact2190) (dec_false fact2191)
    (dec_false fact2192) (dec_false fact2193) (dec_true fact2194) (dec_false fact2195) (dec_false
    fact2196) (dec_false fact2197) (dec_false fact2198) (dec_false fact2199) (dec_false fact2200)
    (dec_false fact2201) (dec_true fact2202) (dec_false fact2203) (dec_false fact2204) (dec_false
    fact2205) (dec_false fact2206) (dec_false fact2207) (dec_false fact2208) (dec_false fact2209)
    (dec_false fact2210) (dec_true fact2211) (dec_false fact2212) (dec_false fact2213)

/-- Existence of the indicated topological profile. -/
theorem existsRow665 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134480943 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedComb)), inferInstance, realises665⟩
-- 100000000011100000100000000100: product(hewitt-condensed-comb, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness675 : (T0Space ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(RegularSpace ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)))) := ⟨fact2214,
    fact2215, fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223,
    fact2224, fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2231, fact2232,
    fact2233, fact2234, fact2235, fact2236, fact2237, fact2238, fact2239, fact2240, fact2241,
    fact2242, fact2243⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises675 : Core.studyRow ((TopologyByExample.HewittCondensedComb) ×
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (134487041 : Nat).testBit i.val) :=
  Core.mk_realises 134487041 (dec_true fact2214) (dec_false fact2215) (dec_false fact2216)
    (dec_false fact2217) (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false
    fact2221) (dec_false fact2222) (dec_false fact2223) (dec_true fact2224) (dec_true fact2225)
    (dec_true fact2226) (dec_false fact2227) (dec_false fact2228) (dec_false fact2229) (dec_false
    fact2230) (dec_false fact2231) (dec_true fact2232) (dec_false fact2233) (dec_false fact2234)
    (dec_false fact2235) (dec_false fact2236) (dec_false fact2237) (dec_false fact2238) (dec_false
    fact2239) (dec_false fact2240) (dec_true fact2241) (dec_false fact2242) (dec_false fact2243)

/-- Existence of the indicated topological profile. -/
theorem existsRow675 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487041 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedComb) × (TopologyByExample.IntegerBroom)), inferInstance,
    realises675⟩
-- 000001000011100000100000000100: product(hewitt-condensed-comb, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness679 : (¬(T0Space ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittCondensedComb) × (WithTopology
    Bool ⊤))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.HewittCondensedComb) × (WithTopology
    Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittCondensedComb) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.HewittCondensedComb)
    × (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedComb)
    × (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittCondensedComb) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤))) ∧ (¬(CompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HewittCondensedComb) ×
    (WithTopology Bool ⊤)))) := ⟨fact2244, fact2245, fact2246, fact2247, fact2248, fact2249,
    fact2250, fact2251, fact2252, fact2253, fact2254, fact2255, fact2256, fact2257, fact2258,
    fact2259, fact2260, fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267,
    fact2268, fact2269, fact2270, fact2271, fact2272, fact2273⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises679 : Core.studyRow ((TopologyByExample.HewittCondensedComb) × (WithTopology Bool
    ⊤)) = (fun i ↦ (134487072 : Nat).testBit i.val) :=
  Core.mk_realises 134487072 (dec_false fact2244) (dec_false fact2245) (dec_false fact2246)
    (dec_false fact2247) (dec_false fact2248) (dec_true fact2249) (dec_false fact2250) (dec_false
    fact2251) (dec_false fact2252) (dec_false fact2253) (dec_true fact2254) (dec_true fact2255)
    (dec_true fact2256) (dec_false fact2257) (dec_false fact2258) (dec_false fact2259) (dec_false
    fact2260) (dec_false fact2261) (dec_true fact2262) (dec_false fact2263) (dec_false fact2264)
    (dec_false fact2265) (dec_false fact2266) (dec_false fact2267) (dec_false fact2268) (dec_false
    fact2269) (dec_false fact2270) (dec_true fact2271) (dec_false fact2272) (dec_false fact2273)

/-- Existence of the indicated topological profile. -/
theorem existsRow679 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487072 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedComb) × (WithTopology Bool ⊤)), inferInstance, realises679⟩
-- 111101000011100000100000000100: hewitt-condensed-comb

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness680 : (T0Space TopologyByExample.HewittCondensedComb) ∧ (T1Space
    TopologyByExample.HewittCondensedComb) ∧ (T2Space TopologyByExample.HewittCondensedComb) ∧
    (T25Space TopologyByExample.HewittCondensedComb) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.HewittCondensedComb)) ∧
    (RegularSpace TopologyByExample.HewittCondensedComb) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(NormalSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittCondensedComb)) ∧ (PreconnectedSpace
    TopologyByExample.HewittCondensedComb) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedComb) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittCondensedComb) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittCondensedComb)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittCondensedComb) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedComb)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedComb) ∧ (¬(CompactSpace
    TopologyByExample.HewittCondensedComb)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittCondensedComb)) := ⟨Shared03.fact741, Shared03.fact735,
    Shared03.fact734, Shared01.fact274, Shared03.fact743, Shared03.fact721, Shared03.fact744,
    Shared03.fact727, Shared01.fact260, Shared01.fact270, Shared01.fact261, Shared01.fact240,
    Shared01.fact241, Shared03.fact723, Shared03.fact724, Shared01.fact268, fact2274,
    Shared01.fact267, Shared03.fact720, Shared01.fact266, Shared01.fact272, Shared01.fact273,
    Shared01.fact275, Shared01.fact271, Shared01.fact263, Shared01.fact252, Shared01.fact253,
    Shared01.fact262, Shared01.fact250, Shared01.fact269⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises680 : Core.studyRow (TopologyByExample.HewittCondensedComb) = (fun i ↦ (134487087
    : Nat).testBit i.val) :=
  Core.mk_realises 134487087 (dec_true Shared03.fact741) (dec_true Shared03.fact735) (dec_true
    Shared03.fact734) (dec_true Shared01.fact274) (dec_false Shared03.fact743) (dec_true
    Shared03.fact721) (dec_false Shared03.fact744) (dec_false Shared03.fact727) (dec_false
    Shared01.fact260) (dec_false Shared01.fact270) (dec_true Shared01.fact261) (dec_true
    Shared01.fact240) (dec_true Shared01.fact241) (dec_false Shared03.fact723) (dec_false
    Shared03.fact724) (dec_false Shared01.fact268) (dec_false fact2274) (dec_false
    Shared01.fact267) (dec_true Shared03.fact720) (dec_false Shared01.fact266) (dec_false
    Shared01.fact272) (dec_false Shared01.fact273) (dec_false Shared01.fact275) (dec_false
    Shared01.fact271) (dec_false Shared01.fact263) (dec_false Shared01.fact252) (dec_false
    Shared01.fact253) (dec_true Shared01.fact262) (dec_false Shared01.fact250) (dec_false
    Shared01.fact269)

/-- Existence of the indicated topological profile. -/
theorem existsRow680 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487087 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittCondensedComb), inferInstance, realises680⟩
-- 111000000010010000100000000100: wedge(kirch-space, hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness688 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact2275, fact2276, fact2277, fact2278,
    fact2279, fact2280, fact2281, fact2282, fact2283, fact2284, fact2285, fact2286, fact2287,
    fact2288, fact2289, fact2290, fact2291, fact2292, fact2293, fact2294, fact2295, fact2296,
    fact2297, fact2298, fact2299, fact2300, fact2301, fact2302, fact2303, fact2304⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises688 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦
    (134489095 : Nat).testBit i.val) :=
  Core.mk_realises 134489095 (dec_true fact2275) (dec_true fact2276) (dec_true fact2277) (dec_false
    fact2278) (dec_false fact2279) (dec_false fact2280) (dec_false fact2281) (dec_false fact2282)
    (dec_false fact2283) (dec_false fact2284) (dec_true fact2285) (dec_false fact2286) (dec_false
    fact2287) (dec_true fact2288) (dec_false fact2289) (dec_false fact2290) (dec_false fact2291)
    (dec_false fact2292) (dec_true fact2293) (dec_false fact2294) (dec_false fact2295) (dec_false
    fact2296) (dec_false fact2297) (dec_false fact2298) (dec_false fact2299) (dec_false fact2300)
    (dec_false fact2301) (dec_true fact2302) (dec_false fact2303) (dec_false fact2304)

/-- Existence of the indicated topological profile. -/
theorem existsRow688 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489095 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises688⟩
-- 000001000010010000100000000100: product(hewitt-bernstein-tpd, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness690 : (¬(T0Space ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(T25Space ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology
    Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology
    Bool ⊤))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space)
    × (WithTopology Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space)
    × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittBernsteinTPD.Space)
    × (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.HewittBernsteinTPD.Space)
    × (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittBernsteinTPD.Space) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)))) := ⟨fact2305,
    fact2306, fact2307, fact2308, fact2309, fact2310, fact2311, fact2312, fact2313, fact2314,
    fact2315, fact2316, fact2317, fact2318, fact2319, fact2320, fact2321, fact2322, fact2323,
    fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332,
    fact2333, fact2334⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises690 : Core.studyRow ((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology
    Bool ⊤)) = (fun i ↦ (134489120 : Nat).testBit i.val) :=
  Core.mk_realises 134489120 (dec_false fact2305) (dec_false fact2306) (dec_false fact2307)
    (dec_false fact2308) (dec_false fact2309) (dec_true fact2310) (dec_false fact2311) (dec_false
    fact2312) (dec_false fact2313) (dec_false fact2314) (dec_true fact2315) (dec_false fact2316)
    (dec_false fact2317) (dec_true fact2318) (dec_false fact2319) (dec_false fact2320) (dec_false
    fact2321) (dec_false fact2322) (dec_true fact2323) (dec_false fact2324) (dec_false fact2325)
    (dec_false fact2326) (dec_false fact2327) (dec_false fact2328) (dec_false fact2329) (dec_false
    fact2330) (dec_false fact2331) (dec_true fact2332) (dec_false fact2333) (dec_false fact2334)

/-- Existence of the indicated topological profile. -/
theorem existsRow690 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489120 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittBernsteinTPD.Space) × (WithTopology Bool ⊤)), inferInstance,
    realises690⟩
-- 111101000010010000100000000100: wedge(hewitt-bernstein-tpd, hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness691 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedBernsteinCone)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedBernsteinCone)))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact2335, fact2336, fact2337, fact2338,
    fact2339, fact2340, fact2341, fact2342, fact2343, fact2344, fact2345, fact2346, fact2347,
    fact2348, fact2349, fact2350, fact2351, fact2352, fact2353, fact2354, fact2355, fact2356,
    fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363, fact2364⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises691 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space) (TopologyByExample.HewittCondensedBernsteinCone))
    = (fun i ↦ (134489135 : Nat).testBit i.val) :=
  Core.mk_realises 134489135 (dec_true fact2335) (dec_true fact2336) (dec_true fact2337) (dec_true
    fact2338) (dec_false fact2339) (dec_true fact2340) (dec_false fact2341) (dec_false fact2342)
    (dec_false fact2343) (dec_false fact2344) (dec_true fact2345) (dec_false fact2346) (dec_false
    fact2347) (dec_true fact2348) (dec_false fact2349) (dec_false fact2350) (dec_false fact2351)
    (dec_false fact2352) (dec_true fact2353) (dec_false fact2354) (dec_false fact2355) (dec_false
    fact2356) (dec_false fact2357) (dec_false fact2358) (dec_false fact2359) (dec_false fact2360)
    (dec_false fact2361) (dec_true fact2362) (dec_false fact2363) (dec_false fact2364)

/-- Existence of the indicated topological profile. -/
theorem existsRow691 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489135 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises691⟩
-- 100000000011010000100000000100: wedge(khalimsky-line, hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness693 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)))) := ⟨fact2365, fact2366, fact2367, fact2368,
    fact2369, fact2370, fact2371, fact2372, fact2373, fact2374, fact2375, fact2376, fact2377,
    fact2378, fact2379, fact2380, fact2381, fact2382, fact2383, fact2384, fact2385, fact2386,
    fact2387, fact2388, fact2389, fact2390, fact2391, fact2392, fact2393, fact2394⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises693 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.HewittCondensedBernsteinCone)) = (fun i ↦
    (134491137 : Nat).testBit i.val) :=
  Core.mk_realises 134491137 (dec_true fact2365) (dec_false fact2366) (dec_false fact2367)
    (dec_false fact2368) (dec_false fact2369) (dec_false fact2370) (dec_false fact2371) (dec_false
    fact2372) (dec_false fact2373) (dec_false fact2374) (dec_true fact2375) (dec_true fact2376)
    (dec_false fact2377) (dec_true fact2378) (dec_false fact2379) (dec_false fact2380) (dec_false
    fact2381) (dec_false fact2382) (dec_true fact2383) (dec_false fact2384) (dec_false fact2385)
    (dec_false fact2386) (dec_false fact2387) (dec_false fact2388) (dec_false fact2389) (dec_false
    fact2390) (dec_false fact2391) (dec_true fact2392) (dec_false fact2393) (dec_false fact2394)

/-- Existence of the indicated topological profile. -/
theorem existsRow693 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491137 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.HewittCondensedBernsteinCone)), inferInstance, realises693⟩
-- 000001000011110000100000000100: product(hewitt-condensed-bernstein-cone, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness705 : (¬(T0Space ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology
    Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool
    ⊤)))) ∧ (¬(T2Space ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤))))
    ∧ (¬(T25Space ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧ (RegularSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology
    Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology
    Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))
    ∧ (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool
    ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology
    Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.HewittCondensedBernsteinCone)
    × (WithTopology Bool ⊤))) ∧ (¬(CompactSpace ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)))) := ⟨fact2395,
    fact2396, fact2397, fact2398, fact2399, fact2400, fact2401, fact2402, fact2403, fact2404,
    fact2405, fact2406, fact2407, fact2408, fact2409, fact2410, fact2411, fact2412, fact2413,
    fact2414, fact2415, fact2416, fact2417, fact2418, fact2419, fact2420, fact2421, fact2422,
    fact2423, fact2424⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises705 : Core.studyRow ((TopologyByExample.HewittCondensedBernsteinCone) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (134495264 : Nat).testBit i.val) :=
  Core.mk_realises 134495264 (dec_false fact2395) (dec_false fact2396) (dec_false fact2397)
    (dec_false fact2398) (dec_false fact2399) (dec_true fact2400) (dec_false fact2401) (dec_false
    fact2402) (dec_false fact2403) (dec_false fact2404) (dec_true fact2405) (dec_true fact2406)
    (dec_true fact2407) (dec_true fact2408) (dec_false fact2409) (dec_false fact2410) (dec_false
    fact2411) (dec_false fact2412) (dec_true fact2413) (dec_false fact2414) (dec_false fact2415)
    (dec_false fact2416) (dec_false fact2417) (dec_false fact2418) (dec_false fact2419) (dec_false
    fact2420) (dec_false fact2421) (dec_true fact2422) (dec_false fact2423) (dec_false fact2424)

/-- Existence of the indicated topological profile. -/
theorem existsRow705 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495264 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedBernsteinCone) × (WithTopology Bool ⊤)), inferInstance,
    realises705⟩
-- 111101000011110000100000000100: hewitt-condensed-bernstein-cone

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness706 : (T0Space TopologyByExample.HewittCondensedBernsteinCone) ∧ (T1Space
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (T2Space
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (T25Space
    TopologyByExample.HewittCondensedBernsteinCone) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (RegularSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(NormalSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (PreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.HewittCondensedBernsteinCone))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.HewittCondensedBernsteinCone)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.HewittCondensedBernsteinCone)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.HewittCondensedBernsteinCone) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedBernsteinCone) ∧ (¬(CompactSpace
    TopologyByExample.HewittCondensedBernsteinCone)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittCondensedBernsteinCone)) := ⟨Shared03.fact219, Shared03.fact209,
    Shared03.fact187, Shared03.fact223, Shared03.fact208, Shared03.fact190, Shared03.fact194,
    Shared03.fact201, Shared03.fact202, Shared03.fact217, Shared03.fact203, Shared03.fact188,
    Shared03.fact189, Shared03.fact197, Shared03.fact192, Shared03.fact213, fact2425,
    Shared03.fact212, Shared03.fact191, Shared03.fact220, Shared03.fact221, Shared03.fact222,
    Shared03.fact205, Shared03.fact218, Shared03.fact206, Shared03.fact215, Shared03.fact198,
    Shared03.fact204, Shared03.fact196, Shared03.fact216⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises706 : Core.studyRow (TopologyByExample.HewittCondensedBernsteinCone) = (fun i ↦
    (134495279 : Nat).testBit i.val) :=
  Core.mk_realises 134495279 (dec_true Shared03.fact219) (dec_true Shared03.fact209) (dec_true
    Shared03.fact187) (dec_true Shared03.fact223) (dec_false Shared03.fact208) (dec_true
    Shared03.fact190) (dec_false Shared03.fact194) (dec_false Shared03.fact201) (dec_false
    Shared03.fact202) (dec_false Shared03.fact217) (dec_true Shared03.fact203) (dec_true
    Shared03.fact188) (dec_true Shared03.fact189) (dec_true Shared03.fact197) (dec_false
    Shared03.fact192) (dec_false Shared03.fact213) (dec_false fact2425) (dec_false
    Shared03.fact212) (dec_true Shared03.fact191) (dec_false Shared03.fact220) (dec_false
    Shared03.fact221) (dec_false Shared03.fact222) (dec_false Shared03.fact205) (dec_false
    Shared03.fact218) (dec_false Shared03.fact206) (dec_false Shared03.fact215) (dec_false
    Shared03.fact198) (dec_true Shared03.fact204) (dec_false Shared03.fact196) (dec_false
    Shared03.fact216)

/-- Existence of the indicated topological profile. -/
theorem existsRow706 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495279 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittCondensedBernsteinCone), inferInstance, realises706⟩
-- 100000000011111000100000000100: wedge(hewitt-star-doubled-circle, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness720 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)))) := ⟨fact2426, fact2427, fact2428, fact2429,
    fact2430, fact2431, fact2432, fact2433, fact2434, fact2435, fact2436, fact2437, fact2438,
    fact2439, fact2440, fact2441, fact2442, fact2443, fact2444, fact2445, fact2446, fact2447,
    fact2448, fact2449, fact2450, fact2451, fact2452, fact2453, fact2454, fact2455⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises720 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittStarDoubledCircle) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (134511617 : Nat).testBit i.val) :=
  Core.mk_realises 134511617 (dec_true fact2426) (dec_false fact2427) (dec_false fact2428)
    (dec_false fact2429) (dec_false fact2430) (dec_false fact2431) (dec_false fact2432) (dec_false
    fact2433) (dec_false fact2434) (dec_false fact2435) (dec_true fact2436) (dec_true fact2437)
    (dec_true fact2438) (dec_true fact2439) (dec_true fact2440) (dec_false fact2441) (dec_false
    fact2442) (dec_false fact2443) (dec_true fact2444) (dec_false fact2445) (dec_false fact2446)
    (dec_false fact2447) (dec_false fact2448) (dec_false fact2449) (dec_false fact2450) (dec_false
    fact2451) (dec_false fact2452) (dec_true fact2453) (dec_false fact2454) (dec_false fact2455)

/-- Existence of the indicated topological profile. -/
theorem existsRow720 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511617 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittStarDoubledCircle)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises720⟩
-- 110000000011111000100000000100: hewitt-star-doubled-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness721 : (T0Space TopologyByExample.HewittStarDoubledCircle) ∧ (T1Space
    TopologyByExample.HewittStarDoubledCircle) ∧ (¬(T2Space
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(T25Space
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(RegularSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(NormalSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (PreconnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittStarDoubledCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittStarDoubledCircle) ∧ (¬(CompactSpace
    TopologyByExample.HewittStarDoubledCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittStarDoubledCircle)) := ⟨Shared03.fact291, Shared03.fact271,
    Shared03.fact267, Shared03.fact283, Shared03.fact284, Shared03.fact292, Shared03.fact279,
    Shared03.fact275, Shared03.fact276, Shared03.fact290, Shared03.fact280, Shared03.fact289,
    Shared03.fact264, Shared03.fact288, Shared03.fact285, Shared03.fact277, fact2456,
    Shared03.fact287, Shared03.fact270, Shared03.fact286, Shared03.fact293, Shared03.fact295,
    Shared03.fact296, Shared03.fact294, Shared03.fact282, Shared03.fact268, Shared03.fact269,
    Shared03.fact281, Shared03.fact266, Shared03.fact265⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises721 : Core.studyRow (TopologyByExample.HewittStarDoubledCircle) = (fun i ↦
    (134511619 : Nat).testBit i.val) :=
  Core.mk_realises 134511619 (dec_true Shared03.fact291) (dec_true Shared03.fact271) (dec_false
    Shared03.fact267) (dec_false Shared03.fact283) (dec_false Shared03.fact284) (dec_false
    Shared03.fact292) (dec_false Shared03.fact279) (dec_false Shared03.fact275) (dec_false
    Shared03.fact276) (dec_false Shared03.fact290) (dec_true Shared03.fact280) (dec_true
    Shared03.fact289) (dec_true Shared03.fact264) (dec_true Shared03.fact288) (dec_true
    Shared03.fact285) (dec_false Shared03.fact277) (dec_false fact2456) (dec_false
    Shared03.fact287) (dec_true Shared03.fact270) (dec_false Shared03.fact286) (dec_false
    Shared03.fact293) (dec_false Shared03.fact295) (dec_false Shared03.fact296) (dec_false
    Shared03.fact294) (dec_false Shared03.fact282) (dec_false Shared03.fact268) (dec_false
    Shared03.fact269) (dec_true Shared03.fact281) (dec_false Shared03.fact266) (dec_false
    Shared03.fact265)

/-- Existence of the indicated topological profile. -/
theorem existsRow721 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511619 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittStarDoubledCircle), inferInstance, realises721⟩
-- 110000000011111100100000000100: wedge(cofinite-reals, hewitt-condensed-bernstein-niemytzki)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness732 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℝ) (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)))) := ⟨fact2458, fact2459,
    fact2460, fact2461, fact2462, fact2463, fact2464, fact2465, fact2466, fact2467, fact2468,
    fact2470, fact2472, fact2473, fact2474, fact2475, fact2477, fact2478, fact2479, fact2480,
    fact2481, fact2482, fact2483, fact2484, fact2485, fact2486, fact2487, fact2488, fact2489,
    fact2490⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises732 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) = (fun i ↦ (134544387 :
    Nat).testBit i.val) :=
  Core.mk_realises 134544387 (dec_true fact2458) (dec_true fact2459) (dec_false fact2460)
    (dec_false fact2461) (dec_false fact2462) (dec_false fact2463) (dec_false fact2464) (dec_false
    fact2465) (dec_false fact2466) (dec_false fact2467) (dec_true fact2468) (dec_true fact2470)
    (dec_true fact2472) (dec_true fact2473) (dec_true fact2474) (dec_true fact2475) (dec_false
    fact2477) (dec_false fact2478) (dec_true fact2479) (dec_false fact2480) (dec_false fact2481)
    (dec_false fact2482) (dec_false fact2483) (dec_false fact2484) (dec_false fact2485) (dec_false
    fact2486) (dec_false fact2487) (dec_true fact2488) (dec_false fact2489) (dec_false fact2490)

/-- Existence of the indicated topological profile. -/
theorem existsRow732 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544387 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℝ)
    (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)), inferInstance, realises732⟩
-- 000001000011111100100000000100: product(hewitt-condensed-bernstein-niemytzki, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness735 : (¬(T0Space ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T1Space
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool
    ⊤)))) ∧ (¬(T25Space ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (RegularSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool
    ⊤))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology
    Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (LocallyConnectedSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤))) ∧
    (¬(CompactSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology
    Bool ⊤)))) ∧ (¬(ParacompactSpace ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)))) := ⟨fact2491, fact2492, fact2493, fact2494, fact2495, fact2496,
    fact2497, fact2498, fact2499, fact2500, fact2501, fact2502, fact2503, fact2504, fact2505,
    fact2506, fact2507, fact2508, fact2509, fact2510, fact2511, fact2512, fact2513, fact2514,
    fact2515, fact2516, fact2517, fact2518, fact2519, fact2520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises735 : Core.studyRow ((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ×
    (WithTopology Bool ⊤)) = (fun i ↦ (134544416 : Nat).testBit i.val) :=
  Core.mk_realises 134544416 (dec_false fact2491) (dec_false fact2492) (dec_false fact2493)
    (dec_false fact2494) (dec_false fact2495) (dec_true fact2496) (dec_false fact2497) (dec_false
    fact2498) (dec_false fact2499) (dec_false fact2500) (dec_true fact2501) (dec_true fact2502)
    (dec_true fact2503) (dec_true fact2504) (dec_true fact2505) (dec_true fact2506) (dec_false
    fact2507) (dec_false fact2508) (dec_true fact2509) (dec_false fact2510) (dec_false fact2511)
    (dec_false fact2512) (dec_false fact2513) (dec_false fact2514) (dec_false fact2515) (dec_false
    fact2516) (dec_false fact2517) (dec_true fact2518) (dec_false fact2519) (dec_false fact2520)

/-- Existence of the indicated topological profile. -/
theorem existsRow735 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544416 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) × (WithTopology Bool ⊤)),
    inferInstance, realises735⟩
-- 111101000011111100100000000100: hewitt-condensed-bernstein-niemytzki

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness736 : (T0Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (T1Space TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧ (T2Space
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧ (T25Space
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (RegularSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(NormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (PreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)
    ∧ (LocallyConnectedSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (LocallyPathConnectedSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))
    ∧ (¬(DiscreteTopology TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.HewittCondensedBernsteinNiemytzki.Space))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) ∧ (¬(CompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittCondensedBernsteinNiemytzki.Space)) := ⟨fact2007, fact2006, fact2005,
    fact2053, fact2010, fact2003, fact2011, fact2017, fact2019, fact2021, fact2068, fact2469,
    fact2471, fact2028, fact2027, fact2031, fact2521, fact2522, fact2008, fact2070, fact2074,
    fact2076, fact2078, fact2080, fact2069, fact2084, fact2086, fact2045, fact2090, fact2048⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises736 : Core.studyRow (TopologyByExample.HewittCondensedBernsteinNiemytzki.Space) =
    (fun i ↦ (134544431 : Nat).testBit i.val) :=
  Core.mk_realises 134544431 (dec_true fact2007) (dec_true fact2006) (dec_true fact2005) (dec_true
    fact2053) (dec_false fact2010) (dec_true fact2003) (dec_false fact2011) (dec_false fact2017)
    (dec_false fact2019) (dec_false fact2021) (dec_true fact2068) (dec_true fact2469) (dec_true
    fact2471) (dec_true fact2028) (dec_true fact2027) (dec_true fact2031) (dec_false fact2521)
    (dec_false fact2522) (dec_true fact2008) (dec_false fact2070) (dec_false fact2074) (dec_false
    fact2076) (dec_false fact2078) (dec_false fact2080) (dec_false fact2069) (dec_false fact2084)
    (dec_false fact2086) (dec_true fact2045) (dec_false fact2090) (dec_false fact2048)

/-- Existence of the indicated topological profile. -/
theorem existsRow736 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544431 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittCondensedBernsteinNiemytzki.Space), inferInstance, realises736⟩
-- 111101000000000000010000000100: sum(omega-one, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness747 : (T0Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact2523, fact2524, fact2525, fact2526,
    fact2527, fact2528, fact2529, fact2530, fact2531, fact2532, fact2534, fact2535, fact2536,
    fact2537, fact2538, fact2539, fact2540, fact2541, fact2542, fact2543, fact2544, fact2545,
    fact2546, fact2547, fact2548, fact2549, fact2550, fact2551, fact2552, fact2553⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises747 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134742063 : Nat).testBit i.val) :=
  Core.mk_realises 134742063 (dec_true fact2523) (dec_true fact2524) (dec_true fact2525) (dec_true
    fact2526) (dec_false fact2527) (dec_true fact2528) (dec_false fact2529) (dec_false fact2530)
    (dec_false fact2531) (dec_false fact2532) (dec_false fact2534) (dec_false fact2535) (dec_false
    fact2536) (dec_false fact2537) (dec_false fact2538) (dec_false fact2539) (dec_false fact2540)
    (dec_false fact2541) (dec_false fact2542) (dec_true fact2543) (dec_false fact2544) (dec_false
    fact2545) (dec_false fact2546) (dec_false fact2547) (dec_false fact2548) (dec_false fact2549)
    (dec_false fact2550) (dec_true fact2551) (dec_false fact2552) (dec_false fact2553)

/-- Existence of the indicated topological profile. -/
theorem existsRow747 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742063 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance,
    realises747⟩
-- 111101000000010000010000000100: sum(hewitt-bernstein-tpd, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness767 : (T0Space ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T1Space
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (T2Space ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T25Space
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.HewittBernsteinTPD.Space)
    ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (RegularSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)))
    ∧ (¬(CompactSpace ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space))))
    := ⟨fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560, fact2561, fact2562,
    fact2563, fact2564, fact2565, fact2566, fact2567, fact2568, fact2569, fact2570, fact2571,
    fact2572, fact2573, fact2574, fact2575, fact2576, fact2577, fact2578, fact2579, fact2580,
    fact2581, fact2582, fact2583⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises767 : Core.studyRow ((TopologyByExample.HewittBernsteinTPD.Space) ⊕
    (TopologyByExample.HewittBernsteinTPD.Space)) = (fun i ↦ (134750255 : Nat).testBit i.val) :=
  Core.mk_realises 134750255 (dec_true fact2554) (dec_true fact2555) (dec_true fact2556) (dec_true
    fact2557) (dec_false fact2558) (dec_true fact2559) (dec_false fact2560) (dec_false fact2561)
    (dec_false fact2562) (dec_false fact2563) (dec_false fact2564) (dec_false fact2565) (dec_false
    fact2566) (dec_true fact2567) (dec_false fact2568) (dec_false fact2569) (dec_false fact2570)
    (dec_false fact2571) (dec_false fact2572) (dec_true fact2573) (dec_false fact2574) (dec_false
    fact2575) (dec_false fact2576) (dec_false fact2577) (dec_false fact2578) (dec_false fact2579)
    (dec_false fact2580) (dec_true fact2581) (dec_false fact2582) (dec_false fact2583)

/-- Existence of the indicated topological profile. -/
theorem existsRow767 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750255 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.HewittBernsteinTPD.Space) ⊕ (TopologyByExample.HewittBernsteinTPD.Space)),
    inferInstance, realises767⟩
-- 111101000010010000010000000100: wedge(bernstein-connected-set, hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness777 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)))) := ⟨fact2584, fact2585, fact2586, fact2587,
    fact2588, fact2589, fact2590, fact2591, fact2592, fact2593, fact2594, fact2595, fact2596,
    fact2597, fact2598, fact2599, fact2600, fact2601, fact2602, fact2603, fact2604, fact2605,
    fact2606, fact2607, fact2608, fact2609, fact2610, fact2611, fact2612, fact2613⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises777 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.HewittBernsteinTPD.Space)) = (fun
    i ↦ (134751279 : Nat).testBit i.val) :=
  Core.mk_realises 134751279 (dec_true fact2584) (dec_true fact2585) (dec_true fact2586) (dec_true
    fact2587) (dec_false fact2588) (dec_true fact2589) (dec_false fact2590) (dec_false fact2591)
    (dec_false fact2592) (dec_false fact2593) (dec_true fact2594) (dec_false fact2595) (dec_false
    fact2596) (dec_true fact2597) (dec_false fact2598) (dec_false fact2599) (dec_false fact2600)
    (dec_false fact2601) (dec_false fact2602) (dec_true fact2603) (dec_false fact2604) (dec_false
    fact2605) (dec_false fact2606) (dec_false fact2607) (dec_false fact2608) (dec_false fact2609)
    (dec_false fact2610) (dec_true fact2611) (dec_false fact2612) (dec_false fact2613)

/-- Existence of the indicated topological profile. -/
theorem existsRow777 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751279 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.HewittBernsteinTPD.Space)), inferInstance, realises777⟩
-- 111101000010010000110000000100: hewitt-bernstein-tpd

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness810 : (T0Space TopologyByExample.HewittBernsteinTPD.Space) ∧ (T1Space
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (T2Space
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (T25Space
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (RegularSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(NormalSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (PreconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (LocallyConnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.HewittBernsteinTPD.Space) ∧ (¬(CompactSpace
    TopologyByExample.HewittBernsteinTPD.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.HewittBernsteinTPD.Space)) := ⟨Shared02.fact330, Shared02.fact329,
    Shared02.fact356, Shared02.fact355, Shared02.fact332, Shared02.fact328, Shared02.fact333,
    Shared02.fact341, Shared02.fact342, Shared02.fact352, Shared02.fact337, Shared02.fact326,
    Shared02.fact327, Shared02.fact336, Shared02.fact338, Shared02.fact348, fact2616,
    Shared02.fact347, Shared02.fact331, Shared02.fact324, Shared02.fact353, Shared02.fact357,
    Shared02.fact358, Shared02.fact354, Shared02.fact344, Shared02.fact350, Shared02.fact339,
    Shared02.fact343, Shared02.fact335, Shared02.fact351⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises810 : Core.studyRow (TopologyByExample.HewittBernsteinTPD.Space) = (fun i ↦
    (135013423 : Nat).testBit i.val) :=
  Core.mk_realises 135013423 (dec_true Shared02.fact330) (dec_true Shared02.fact329) (dec_true
    Shared02.fact356) (dec_true Shared02.fact355) (dec_false Shared02.fact332) (dec_true
    Shared02.fact328) (dec_false Shared02.fact333) (dec_false Shared02.fact341) (dec_false
    Shared02.fact342) (dec_false Shared02.fact352) (dec_true Shared02.fact337) (dec_false
    Shared02.fact326) (dec_false Shared02.fact327) (dec_true Shared02.fact336) (dec_false
    Shared02.fact338) (dec_false Shared02.fact348) (dec_false fact2616) (dec_false
    Shared02.fact347) (dec_true Shared02.fact331) (dec_true Shared02.fact324) (dec_false
    Shared02.fact353) (dec_false Shared02.fact357) (dec_false Shared02.fact358) (dec_false
    Shared02.fact354) (dec_false Shared02.fact344) (dec_false Shared02.fact350) (dec_false
    Shared02.fact339) (dec_true Shared02.fact343) (dec_false Shared02.fact335) (dec_false
    Shared02.fact351)

/-- Existence of the indicated topological profile. -/
theorem existsRow810 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135013423 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.HewittBernsteinTPD.Space), inferInstance, realises810⟩
-- 100000010011111000100000000111: open-extension(hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1357 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle))) := ⟨Shared03.fact861, Shared03.fact862,
    Shared03.fact863, Shared03.fact867, Shared03.fact849, Shared03.fact859, Shared03.fact844,
    Shared03.fact855, Shared03.fact843, Shared03.fact858, Shared03.fact845, Shared03.fact857,
    Shared03.fact840, Shared03.fact852, Shared03.fact853, Shared03.fact851, fact2617, fact1890,
    fact2618, Shared03.fact865, Shared03.fact864, Shared03.fact866, Shared03.fact868,
    Shared03.fact860, Shared03.fact848, Shared03.fact854, Shared03.fact842, Shared03.fact847,
    Shared03.fact841, Shared03.fact856⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1357 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.HewittStarDoubledCircle)) = (fun i ↦ (939818113 : Nat).testBit i.val) :=
  Core.mk_realises 939818113 (dec_true Shared03.fact861) (dec_false Shared03.fact862) (dec_false
    Shared03.fact863) (dec_false Shared03.fact867) (dec_false Shared03.fact849) (dec_false
    Shared03.fact859) (dec_false Shared03.fact844) (dec_true Shared03.fact855) (dec_false
    Shared03.fact843) (dec_false Shared03.fact858) (dec_true Shared03.fact845) (dec_true
    Shared03.fact857) (dec_true Shared03.fact840) (dec_true Shared03.fact852) (dec_true
    Shared03.fact853) (dec_false Shared03.fact851) (dec_false fact2617) (dec_false fact1890)
    (dec_true fact2618) (dec_false Shared03.fact865) (dec_false Shared03.fact864) (dec_false
    Shared03.fact866) (dec_false Shared03.fact868) (dec_false Shared03.fact860) (dec_false
    Shared03.fact848) (dec_false Shared03.fact854) (dec_false Shared03.fact842) (dec_true
    Shared03.fact847) (dec_true Shared03.fact841) (dec_true Shared03.fact856)

/-- Existence of the indicated topological profile. -/
theorem existsRow1357 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939818113 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.HewittStarDoubledCircle)), inferInstance,
    realises1357⟩
-- 100000010011111100100000000111: open-extension(half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1367 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.HalfDisc))) := ⟨fact2619, fact2620,
    fact2621, fact2622, fact2623, fact2624, fact2625, fact2626, fact2627, fact2628, fact2629,
    fact2630, fact2631, fact2632, fact2633, fact2634, fact2635, fact2636, fact2637, fact2638,
    fact2639, fact2640, fact2641, fact2642, fact2643, fact2644, fact2645, fact2647, fact2648,
    fact2649⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1367 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.HalfDisc)) = (fun i ↦ (939850881 : Nat).testBit i.val) :=
  Core.mk_realises 939850881 (dec_true fact2619) (dec_false fact2620) (dec_false fact2621)
    (dec_false fact2622) (dec_false fact2623) (dec_false fact2624) (dec_false fact2625) (dec_true
    fact2626) (dec_false fact2627) (dec_false fact2628) (dec_true fact2629) (dec_true fact2630)
    (dec_true fact2631) (dec_true fact2632) (dec_true fact2633) (dec_true fact2634) (dec_false
    fact2635) (dec_false fact2636) (dec_true fact2637) (dec_false fact2638) (dec_false fact2639)
    (dec_false fact2640) (dec_false fact2641) (dec_false fact2642) (dec_false fact2643) (dec_false
    fact2644) (dec_false fact2645) (dec_true fact2647) (dec_true fact2648) (dec_true fact2649)

/-- Existence of the indicated topological profile. -/
theorem existsRow1367 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939850881 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.HalfDisc)), inferInstance, realises1367⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard05
