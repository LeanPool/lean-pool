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
import LeanPool.TopologyByExample.Operators.ClosedExtension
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
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedCorkscrewBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterDeletedPlankBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.KnasterNonUrysohnBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterOmegaOneDispersionSpaces
public import LeanPool.TopologyByExample.Spaces.KnasterRudinBouquet
public import LeanPool.TopologyByExample.Spaces.KnasterTychonoffPlankBouquet
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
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
import LeanPool.TopologyByExample.Theorems.CompactParacompactProfiles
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
import LeanPool.TopologyByExample.Theorems.DomainTheorySeedValues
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
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
import LeanPool.TopologyByExample.Theorems.OnePointWithTop
import LeanPool.TopologyByExample.Theorems.OpenNatExtension
import LeanPool.TopologyByExample.Theorems.OrdinalRayArcs
import LeanPool.TopologyByExample.Theorems.OriginsMetacompact
import LeanPool.TopologyByExample.Theorems.PSpaces
import LeanPool.TopologyByExample.Theorems.PSpacesPermanence
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.PathlessCone
import LeanPool.TopologyByExample.Theorems.PolishBiconnectedDispersion
import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties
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
import LeanPool.TopologyByExample.Theorems.TriageBatch2Theorems
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard08.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness851 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay))) ∧
    (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(RegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)))) := ⟨fact1417, fact1418,
    fact1419, fact1420, fact1421, fact1422, fact1423, fact1424, fact1425, fact1426, fact1428,
    fact1429, fact1430, fact1431, fact1432, fact1433, fact1434, fact1436, fact1437, fact1438,
    fact1439, fact1440, fact1441, fact1442, fact1443, fact1444, fact1445, fact1446, fact1447,
    fact1448⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises851 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.LeftRay)) = (fun i ↦ (142630913 : Nat).testBit i.val) :=
  Core.mk_realises 142630913 (dec_true fact1417) (dec_false fact1418) (dec_false fact1419)
    (dec_false fact1420) (dec_false fact1421) (dec_false fact1422) (dec_false fact1423) (dec_false
    fact1424) (dec_false fact1425) (dec_false fact1426) (dec_false fact1428) (dec_false fact1429)
    (dec_false fact1430) (dec_true fact1431) (dec_true fact1432) (dec_false fact1433) (dec_false
    fact1434) (dec_false fact1436) (dec_false fact1437) (dec_false fact1438) (dec_false fact1439)
    (dec_false fact1440) (dec_false fact1441) (dec_true fact1442) (dec_false fact1443) (dec_false
    fact1444) (dec_false fact1445) (dec_true fact1446) (dec_false fact1447) (dec_false fact1448)

/-- Existence of the indicated topological profile. -/
theorem existsRow851 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142630913 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.LeftRay)), inferInstance, realises851⟩
-- 100000011000011000000001000100: sum(finite-discrete, left-ray-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness853 : (T0Space ((Bool) ⊕ (TopologyByExample.LeftRay))) ∧ (¬(T1Space ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(T2Space ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(T25Space ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(RegularSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (NormalSpace ((Bool) ⊕ (TopologyByExample.LeftRay))) ∧
    (CompletelyNormalSpace ((Bool) ⊕ (TopologyByExample.LeftRay))) ∧ (¬(PerfectlyNormalSpace
    ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (LocallyConnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))
    ∧ (LocallyPathConnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TotallyDisconnectedSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(TotallySeparatedSpace
    ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) ∧ (TopologyByExample.ScatteredSpace ((Bool) ⊕
    (TopologyByExample.LeftRay))) ∧ (¬(DiscreteTopology ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕ (TopologyByExample.LeftRay))) ∧
    (¬(CompactSpace ((Bool) ⊕ (TopologyByExample.LeftRay)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.LeftRay)))) := ⟨fact1449, fact1450, fact1451, fact1453, fact1455, fact1456,
    fact1457, fact1458, fact1459, fact1460, fact1462, fact1463, fact1464, fact1465, fact1466,
    fact1467, fact1468, fact1470, fact1471, fact1473, fact1475, fact1476, fact1477, fact1478,
    fact1479, fact1481, fact1483, fact1484, fact1485, fact1486⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises853 : Core.studyRow ((Bool) ⊕ (TopologyByExample.LeftRay)) = (fun i ↦ (142631297 :
    Nat).testBit i.val) :=
  Core.mk_realises 142631297 (dec_true fact1449) (dec_false fact1450) (dec_false fact1451)
    (dec_false fact1453) (dec_false fact1455) (dec_false fact1456) (dec_false fact1457) (dec_true
    fact1458) (dec_true fact1459) (dec_false fact1460) (dec_false fact1462) (dec_false fact1463)
    (dec_false fact1464) (dec_true fact1465) (dec_true fact1466) (dec_false fact1467) (dec_false
    fact1468) (dec_false fact1470) (dec_false fact1471) (dec_false fact1473) (dec_false fact1475)
    (dec_false fact1476) (dec_false fact1477) (dec_true fact1478) (dec_false fact1479) (dec_false
    fact1481) (dec_false fact1483) (dec_true fact1484) (dec_false fact1485) (dec_false fact1486)

/-- Existence of the indicated topological profile. -/
theorem existsRow853 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142631297 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.LeftRay)), inferInstance, realises853⟩
-- 100000011011011000100001000100: left-ray-omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness863 : (T0Space TopologyByExample.LeftRay) ∧ (¬(T1Space TopologyByExample.LeftRay))
    ∧ (¬(T2Space TopologyByExample.LeftRay)) ∧ (¬(T25Space TopologyByExample.LeftRay)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.LeftRay)) ∧ (¬(RegularSpace
    TopologyByExample.LeftRay)) ∧ (¬(CompletelyRegularSpace TopologyByExample.LeftRay)) ∧
    (NormalSpace TopologyByExample.LeftRay) ∧ (CompletelyNormalSpace TopologyByExample.LeftRay) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.LeftRay)) ∧ (PreconnectedSpace
    TopologyByExample.LeftRay) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LeftRay) ∧ (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.LeftRay))
    ∧ (LocallyConnectedSpace TopologyByExample.LeftRay) ∧ (LocallyPathConnectedSpace
    TopologyByExample.LeftRay) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LeftRay)) ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.LeftRay))
    ∧ (¬(TopologyByExample.HasDispersionPoint TopologyByExample.LeftRay)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.LeftRay) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.LeftRay)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.LeftRay)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.LeftRay)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.LeftRay)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.LeftRay) ∧ (¬(DiscreteTopology
    TopologyByExample.LeftRay)) ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.LeftRay)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.LeftRay)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.LeftRay) ∧ (¬(CompactSpace
    TopologyByExample.LeftRay)) ∧ (¬(ParacompactSpace TopologyByExample.LeftRay)) := ⟨fact1119,
    fact1120, fact1156, fact1452, fact1454, fact1122, fact1124, fact1127, fact1126, fact1133,
    fact1136, fact1135, fact1148, fact1144, fact1143, fact1161, fact1490, fact1487, fact1140,
    fact1472, fact1474, fact1157, fact1158, fact1409, fact1162, fact1480, fact1482, fact1166,
    fact1170, fact1174⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises863 : Core.studyRow (TopologyByExample.LeftRay) = (fun i ↦ (142896513 :
    Nat).testBit i.val) :=
  Core.mk_realises 142896513 (dec_true fact1119) (dec_false fact1120) (dec_false fact1156)
    (dec_false fact1452) (dec_false fact1454) (dec_false fact1122) (dec_false fact1124) (dec_true
    fact1127) (dec_true fact1126) (dec_false fact1133) (dec_true fact1136) (dec_true fact1135)
    (dec_false fact1148) (dec_true fact1144) (dec_true fact1143) (dec_false fact1161) (dec_false
    fact1490) (dec_false fact1487) (dec_true fact1140) (dec_false fact1472) (dec_false fact1474)
    (dec_false fact1157) (dec_false fact1158) (dec_true fact1409) (dec_false fact1162) (dec_false
    fact1480) (dec_false fact1482) (dec_true fact1166) (dec_false fact1170) (dec_false fact1174)

/-- Existence of the indicated topological profile. -/
theorem existsRow863 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142896513 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LeftRay), inferInstance, realises863⟩
-- 100000000010000000000000000101: product(knaster-kuratowski-fan, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness896 : (T0Space ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T2Space ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (PreconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval))) ∧
    (¬(CompactSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (ParacompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval))) :=
    ⟨fact1491, fact1494, fact1495, fact1496, fact1497, fact1498, fact1499, fact1500, fact1501,
    fact1502, fact1503, fact1504, fact1505, fact1506, fact1507, fact1508, fact1509, fact1510,
    fact1511, fact1512, fact1513, fact1514, fact1515, fact1516, fact1517, fact1518, fact1519,
    fact1520, fact1521, fact1522⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises896 : Core.studyRow ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (671089665 : Nat).testBit i.val) :=
  Core.mk_realises 671089665 (dec_true fact1491) (dec_false fact1494) (dec_false fact1495)
    (dec_false fact1496) (dec_false fact1497) (dec_false fact1498) (dec_false fact1499) (dec_false
    fact1500) (dec_false fact1501) (dec_false fact1502) (dec_true fact1503) (dec_false fact1504)
    (dec_false fact1505) (dec_false fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false
    fact1509) (dec_false fact1510) (dec_false fact1511) (dec_false fact1512) (dec_false fact1513)
    (dec_false fact1514) (dec_false fact1515) (dec_false fact1516) (dec_false fact1517) (dec_false
    fact1518) (dec_false fact1519) (dec_true fact1520) (dec_false fact1521) (dec_true fact1522)

/-- Existence of the indicated topological profile. -/
theorem existsRow896 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089665 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.OverlappingInterval)),
    inferInstance, realises896⟩
-- 000000010010000000000000000101: wedge( integer-broom, indiscrete-loop-blowup(
--   knaster-kuratowski-fan))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness898 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) :=
    ⟨fact1525, fact1527, fact1529, fact1531, fact1533, fact1534, fact1535, fact1537, fact1538,
    fact1539, fact1541, fact1543, fact1545, fact1547, fact1549, fact1551, fact1552, fact1553,
    fact1555, fact1557, fact1559, fact1561, fact1563, fact1565, fact1568, fact1570, fact1572,
    fact1574, fact1576, fact1578⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises898 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))) = (fun i ↦ (671089792 : Nat).testBit i.val) :=
  Core.mk_realises 671089792 (dec_false fact1525) (dec_false fact1527) (dec_false fact1529)
    (dec_false fact1531) (dec_false fact1533) (dec_false fact1534) (dec_false fact1535) (dec_true
    fact1537) (dec_false fact1538) (dec_false fact1539) (dec_true fact1541) (dec_false fact1543)
    (dec_false fact1545) (dec_false fact1547) (dec_false fact1549) (dec_false fact1551) (dec_false
    fact1552) (dec_false fact1553) (dec_false fact1555) (dec_false fact1557) (dec_false fact1559)
    (dec_false fact1561) (dec_false fact1563) (dec_false fact1565) (dec_false fact1568) (dec_false
    fact1570) (dec_false fact1572) (dec_true fact1574) (dec_false fact1576) (dec_true fact1578)

/-- Existence of the indicated topological profile. -/
theorem existsRow898 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089792 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))),
    inferInstance, realises898⟩
-- 100000010010000000000000000101: wedge(integer-broom, knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness899 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact1584, fact1585, fact1586, fact1587,
    fact1588, fact1589, fact1590, fact1592, fact1593, fact1594, fact1598, fact1609, fact1610,
    fact1611, fact1612, fact1613, fact1615, fact1616, fact1618, fact1619, fact1620, fact1621,
    fact1622, fact1623, fact1624, fact1625, fact1626, fact1628, fact1632, fact1634⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises899 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦
    (671089793 : Nat).testBit i.val) :=
  Core.mk_realises 671089793 (dec_true fact1584) (dec_false fact1585) (dec_false fact1586)
    (dec_false fact1587) (dec_false fact1588) (dec_false fact1589) (dec_false fact1590) (dec_true
    fact1592) (dec_false fact1593) (dec_false fact1594) (dec_true fact1598) (dec_false fact1609)
    (dec_false fact1610) (dec_false fact1611) (dec_false fact1612) (dec_false fact1613) (dec_false
    fact1615) (dec_false fact1616) (dec_false fact1618) (dec_false fact1619) (dec_false fact1620)
    (dec_false fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false fact1624) (dec_false
    fact1625) (dec_false fact1626) (dec_true fact1628) (dec_false fact1632) (dec_true fact1634)

/-- Existence of the indicated topological profile. -/
theorem existsRow899 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089793 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KnasterTychonoffPlankBouquet)), inferInstance, realises899⟩
-- 000001110010000000000000000101: indiscrete-loop-blowup(knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness900 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact1635, fact1636, fact1637, fact1638,
    fact1639, fact1642, fact1643, fact1644, fact1645, fact1646, fact1647, fact1648, fact1651,
    fact1653, fact1654, fact1655, fact1656, fact1657, fact1658, fact1659, fact1660, fact1661,
    fact1662, fact1663, fact1666, fact1667, fact1668, fact1669, fact1670, fact1671⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises900 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦ (671089888 : Nat).testBit i.val)
    :=
  Core.mk_realises 671089888 (dec_false fact1635) (dec_false fact1636) (dec_false fact1637)
    (dec_false fact1638) (dec_false fact1639) (dec_true fact1642) (dec_true fact1643) (dec_true
    fact1644) (dec_false fact1645) (dec_false fact1646) (dec_true fact1647) (dec_false fact1648)
    (dec_false fact1651) (dec_false fact1653) (dec_false fact1654) (dec_false fact1655) (dec_false
    fact1656) (dec_false fact1657) (dec_false fact1658) (dec_false fact1659) (dec_false fact1660)
    (dec_false fact1661) (dec_false fact1662) (dec_false fact1663) (dec_false fact1666) (dec_false
    fact1667) (dec_false fact1668) (dec_true fact1669) (dec_false fact1670) (dec_true fact1671)

/-- Existence of the indicated topological profile. -/
theorem existsRow900 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089888 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterTychonoffPlankBouquet)),
    inferInstance, realises900⟩
-- 111111110010000000000000000101: product(knaster-kuratowski-fan, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness901 : (T0Space ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T1Space ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (T2Space ((TopologyByExample.KnasterKuratowskiFan)
    × (OnePoint TopologyByExample.OpenLongRay))) ∧ (T25Space
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (RegularSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (PreconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay))) := ⟨fact1672, fact1673, fact1674, fact1675, fact1676,
    fact1677, fact1678, fact1680, fact1682, fact1683, fact1684, fact1686, fact1687, fact1688,
    fact1689, fact1690, fact1691, fact1692, fact1693, fact1694, fact1695, fact1696, fact1697,
    fact1698, fact1699, fact1700, fact1701, fact1702, fact1703, fact1679⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises901 : Core.studyRow ((TopologyByExample.KnasterKuratowskiFan) × (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (671089919 : Nat).testBit i.val) :=
  Core.mk_realises 671089919 (dec_true fact1672) (dec_true fact1673) (dec_true fact1674) (dec_true
    fact1675) (dec_true fact1676) (dec_true fact1677) (dec_true fact1678) (dec_true fact1680)
    (dec_false fact1682) (dec_false fact1683) (dec_true fact1684) (dec_false fact1686) (dec_false
    fact1687) (dec_false fact1688) (dec_false fact1689) (dec_false fact1690) (dec_false fact1691)
    (dec_false fact1692) (dec_false fact1693) (dec_false fact1694) (dec_false fact1695) (dec_false
    fact1696) (dec_false fact1697) (dec_false fact1698) (dec_false fact1699) (dec_false fact1700)
    (dec_false fact1701) (dec_true fact1702) (dec_false fact1703) (dec_true fact1679)

/-- Existence of the indicated topological profile. -/
theorem existsRow901 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089919 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterKuratowskiFan) × (OnePoint TopologyByExample.OpenLongRay)),
    inferInstance, realises901⟩
-- 000000011010000000000000000101: wedge(knaster-kuratowski-fan, open-extension(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness902 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤)))) := ⟨fact1704, fact1705, fact1706, fact1707, fact1708, fact1709, fact1710, fact1711,
    fact1712, fact1713, fact1714, fact1715, fact1716, fact1717, fact1718, fact1719, fact1722,
    fact1724, fact1725, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731, fact1732,
    fact1733, fact1734, fact1720, fact1735⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises902 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (TopologyByExample.OpenExtension (WithTopology Bool
    ⊤))) = (fun i ↦ (671090048 : Nat).testBit i.val) :=
  Core.mk_realises 671090048 (dec_false fact1704) (dec_false fact1705) (dec_false fact1706)
    (dec_false fact1707) (dec_false fact1708) (dec_false fact1709) (dec_false fact1710) (dec_true
    fact1711) (dec_true fact1712) (dec_false fact1713) (dec_true fact1714) (dec_false fact1715)
    (dec_false fact1716) (dec_false fact1717) (dec_false fact1718) (dec_false fact1719) (dec_false
    fact1722) (dec_false fact1724) (dec_false fact1725) (dec_false fact1726) (dec_false fact1727)
    (dec_false fact1728) (dec_false fact1729) (dec_false fact1730) (dec_false fact1731) (dec_false
    fact1732) (dec_false fact1733) (dec_true fact1734) (dec_false fact1720) (dec_true fact1735)

/-- Existence of the indicated topological profile. -/
theorem existsRow902 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090048 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))), inferInstance, realises902⟩
-- 100000011010000000000000000101: wedge(right-order-naturals, knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness903 : (T0Space (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Topology.WithUpper
    ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (Topology.WithUpper ℕ) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) := ⟨fact1736, fact1737, fact1738, fact1739,
    fact1740, fact1741, fact1742, fact1743, fact1744, fact1745, fact1746, fact1748, fact1750,
    fact1751, fact1755, fact1757, fact1758, fact1759, fact1762, fact1763, fact1765, fact1767,
    fact1769, fact1771, fact1772, fact1773, fact1775, fact1776, fact1778, fact1779⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises903 : Core.studyRow (TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) = (fun i ↦ (671090049 : Nat).testBit i.val)
    :=
  Core.mk_realises 671090049 (dec_true fact1736) (dec_false fact1737) (dec_false fact1738)
    (dec_false fact1739) (dec_false fact1740) (dec_false fact1741) (dec_false fact1742) (dec_true
    fact1743) (dec_true fact1744) (dec_false fact1745) (dec_true fact1746) (dec_false fact1748)
    (dec_false fact1750) (dec_false fact1751) (dec_false fact1755) (dec_false fact1757) (dec_false
    fact1758) (dec_false fact1759) (dec_false fact1762) (dec_false fact1763) (dec_false fact1765)
    (dec_false fact1767) (dec_false fact1769) (dec_false fact1771) (dec_false fact1772) (dec_false
    fact1773) (dec_false fact1775) (dec_true fact1776) (dec_false fact1778) (dec_true fact1779)

/-- Existence of the indicated topological profile. -/
theorem existsRow903 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090049 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Topology.WithUpper ℕ)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)), inferInstance, realises903⟩
-- 000001111010000000000000000101: indiscrete-loop-blowup(knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness904 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) := ⟨fact1780, fact1781, fact1782, fact1783,
    fact1784, fact1785, fact1786, fact1787, fact1788, fact1789, fact1790, fact1791, fact1792,
    fact1793, fact1794, fact1795, fact1796, fact1797, fact1798, fact1799, fact1800, fact1801,
    fact1802, fact1803, fact1806, fact1807, fact1808, fact1809, fact1810, fact1811⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises904 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) = (fun i ↦ (671090144 : Nat).testBit i.val)
    :=
  Core.mk_realises 671090144 (dec_false fact1780) (dec_false fact1781) (dec_false fact1782)
    (dec_false fact1783) (dec_false fact1784) (dec_true fact1785) (dec_true fact1786) (dec_true
    fact1787) (dec_true fact1788) (dec_false fact1789) (dec_true fact1790) (dec_false fact1791)
    (dec_false fact1792) (dec_false fact1793) (dec_false fact1794) (dec_false fact1795) (dec_false
    fact1796) (dec_false fact1797) (dec_false fact1798) (dec_false fact1799) (dec_false fact1800)
    (dec_false fact1801) (dec_false fact1802) (dec_false fact1803) (dec_false fact1806) (dec_false
    fact1807) (dec_false fact1808) (dec_true fact1809) (dec_false fact1810) (dec_true fact1811)

/-- Existence of the indicated topological profile. -/
theorem existsRow904 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090144 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterOmegaOnePlusOneBouquet)),
    inferInstance, realises904⟩
-- 111111111010000000000000000101: wedge(knaster-kuratowski-fan, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness905 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay))) := ⟨fact1812, fact1813, fact1814, fact1815, fact1816,
    fact1817, fact1818, fact1819, fact1820, fact1821, fact1822, fact1823, fact1824, fact1825,
    fact1826, fact1827, fact1829, fact1830, fact1831, fact1828, fact1832, fact1833, fact1834,
    fact1835, fact1836, fact1837, fact1838, fact1839, fact1840, fact1841⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises905 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (OnePoint TopologyByExample.OpenLongRay)) = (fun i ↦
    (671090175 : Nat).testBit i.val) :=
  Core.mk_realises 671090175 (dec_true fact1812) (dec_true fact1813) (dec_true fact1814) (dec_true
    fact1815) (dec_true fact1816) (dec_true fact1817) (dec_true fact1818) (dec_true fact1819)
    (dec_true fact1820) (dec_false fact1821) (dec_true fact1822) (dec_false fact1823) (dec_false
    fact1824) (dec_false fact1825) (dec_false fact1826) (dec_false fact1827) (dec_false fact1829)
    (dec_false fact1830) (dec_false fact1831) (dec_false fact1828) (dec_false fact1832) (dec_false
    fact1833) (dec_false fact1834) (dec_false fact1835) (dec_false fact1836) (dec_false fact1837)
    (dec_false fact1838) (dec_true fact1839) (dec_false fact1840) (dec_true fact1841)

/-- Existence of the indicated topological profile. -/
theorem existsRow905 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090175 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (OnePoint
    TopologyByExample.OpenLongRay)), inferInstance, realises905⟩
-- 000001111110000000000000000101: indiscrete-loop-blowup(knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness906 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))) ∧
    (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))
    ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan))) :=
    ⟨fact1524, fact1526, fact1528, fact1530, fact1532, fact1842, fact1843, fact1536, fact1844,
    fact1845, fact1540, fact1542, fact1544, fact1546, fact1548, fact1550, fact1846, fact1847,
    fact1554, fact1556, fact1558, fact1560, fact1562, fact1564, fact1567, fact1569, fact1571,
    fact1573, fact1575, fact1577⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises906 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (671090656 : Nat).testBit i.val) :=
  Core.mk_realises 671090656 (dec_false fact1524) (dec_false fact1526) (dec_false fact1528)
    (dec_false fact1530) (dec_false fact1532) (dec_true fact1842) (dec_true fact1843) (dec_true
    fact1536) (dec_true fact1844) (dec_true fact1845) (dec_true fact1540) (dec_false fact1542)
    (dec_false fact1544) (dec_false fact1546) (dec_false fact1548) (dec_false fact1550) (dec_false
    fact1846) (dec_false fact1847) (dec_false fact1554) (dec_false fact1556) (dec_false fact1558)
    (dec_false fact1560) (dec_false fact1562) (dec_false fact1564) (dec_false fact1567) (dec_false
    fact1569) (dec_false fact1571) (dec_true fact1573) (dec_false fact1575) (dec_true fact1577)

/-- Existence of the indicated topological profile. -/
theorem existsRow906 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090656 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KnasterKuratowskiFan)),
    inferInstance, realises906⟩
-- 110000000011000000000000000101: wedge(warsaw-circle, line-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness910 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.LineWithOrigins Bool)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool))) := ⟨fact1852, fact1853, fact1857, fact1859,
    fact1861, fact1864, fact1866, fact1870, fact1872, fact1874, fact1875, fact1876, fact1877,
    fact1878, fact1879, fact1880, fact1884, fact1885, fact1888, fact1883, fact1890, fact1892,
    fact1896, fact1898, fact1900, fact1902, fact1904, fact1906, fact1909, fact1911⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises910 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.LineWithOrigins Bool)) = (fun i ↦
    (671091715 : Nat).testBit i.val) :=
  Core.mk_realises 671091715 (dec_true fact1852) (dec_true fact1853) (dec_false fact1857)
    (dec_false fact1859) (dec_false fact1861) (dec_false fact1864) (dec_false fact1866) (dec_false
    fact1870) (dec_false fact1872) (dec_false fact1874) (dec_true fact1875) (dec_true fact1876)
    (dec_false fact1877) (dec_false fact1878) (dec_false fact1879) (dec_false fact1880) (dec_false
    fact1884) (dec_false fact1885) (dec_false fact1888) (dec_false fact1883) (dec_false fact1890)
    (dec_false fact1892) (dec_false fact1896) (dec_false fact1898) (dec_false fact1900) (dec_false
    fact1902) (dec_false fact1904) (dec_true fact1906) (dec_false fact1909) (dec_true fact1911)

/-- Existence of the indicated topological profile. -/
theorem existsRow910 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091715 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.LineWithOrigins Bool)), inferInstance, realises910⟩
-- 000001110011000000000000000101: indiscrete-tail-blowup( uniform-cone(
--   knaster-tychonoff-plank-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness913 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) := ⟨fact1913, fact1914, fact1918, fact1919,
    fact1920, fact1922, fact1924, fact1927, fact1929, fact1931, fact1933, fact1916, fact1917,
    fact1935, fact1937, fact1938, fact1939, fact1940, fact1941, fact1942, fact1943, fact1944,
    fact1945, fact1946, fact1949, fact1950, fact1951, fact1953, fact1955, fact1957⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises913 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))) = (fun i ↦
    (671091936 : Nat).testBit i.val) :=
  Core.mk_realises 671091936 (dec_false fact1913) (dec_false fact1914) (dec_false fact1918)
    (dec_false fact1919) (dec_false fact1920) (dec_true fact1922) (dec_true fact1924) (dec_true
    fact1927) (dec_false fact1929) (dec_false fact1931) (dec_true fact1933) (dec_true fact1916)
    (dec_false fact1917) (dec_false fact1935) (dec_false fact1937) (dec_false fact1938) (dec_false
    fact1939) (dec_false fact1940) (dec_false fact1941) (dec_false fact1942) (dec_false fact1943)
    (dec_false fact1944) (dec_false fact1945) (dec_false fact1946) (dec_false fact1949) (dec_false
    fact1950) (dec_false fact1951) (dec_true fact1953) (dec_false fact1955) (dec_true fact1957)

/-- Existence of the indicated topological profile. -/
theorem existsRow913 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091936 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))), inferInstance, realises913⟩
-- 000001110011100000000000000101: indiscrete-loop-blowup( uniform-cone(
--   knaster-tychonoff-plank-bouquet))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness923 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) := ⟨fact1958, fact1959, fact1960, fact1961,
    fact1962, fact1963, fact1964, fact1965, fact1966, fact1967, fact1968, fact1969, fact1971,
    fact1972, fact1973, fact1974, fact1975, fact1976, fact1977, fact1978, fact1979, fact1980,
    fact1981, fact1982, fact1984, fact1985, fact1986, fact1987, fact1988, fact1989⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises923 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))) = (fun i ↦
    (671096032 : Nat).testBit i.val) :=
  Core.mk_realises 671096032 (dec_false fact1958) (dec_false fact1959) (dec_false fact1960)
    (dec_false fact1961) (dec_false fact1962) (dec_true fact1963) (dec_true fact1964) (dec_true
    fact1965) (dec_false fact1966) (dec_false fact1967) (dec_true fact1968) (dec_true fact1969)
    (dec_true fact1971) (dec_false fact1972) (dec_false fact1973) (dec_false fact1974) (dec_false
    fact1975) (dec_false fact1976) (dec_false fact1977) (dec_false fact1978) (dec_false fact1979)
    (dec_false fact1980) (dec_false fact1981) (dec_false fact1982) (dec_false fact1984) (dec_false
    fact1985) (dec_false fact1986) (dec_true fact1987) (dec_false fact1988) (dec_true fact1989)

/-- Existence of the indicated topological profile. -/
theorem existsRow923 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096032 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))), inferInstance, realises923⟩
-- 111111110011100000000000000101: uniform-cone(knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness924 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact1990, fact1991, fact1992, fact1995,
    fact1996, fact1921, fact1923, fact1926, fact1928, fact1930, fact1932, fact1915, fact1970,
    fact1934, fact1936, fact1997, fact1998, fact1999, fact2000, fact2002, fact2006, fact2007,
    fact2008, fact2009, fact2005, fact2004, fact2011, fact1952, fact1954, fact1956⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises924 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦ (671096063 : Nat).testBit i.val)
    :=
  Core.mk_realises 671096063 (dec_true fact1990) (dec_true fact1991) (dec_true fact1992) (dec_true
    fact1995) (dec_true fact1996) (dec_true fact1921) (dec_true fact1923) (dec_true fact1926)
    (dec_false fact1928) (dec_false fact1930) (dec_true fact1932) (dec_true fact1915) (dec_true
    fact1970) (dec_false fact1934) (dec_false fact1936) (dec_false fact1997) (dec_false fact1998)
    (dec_false fact1999) (dec_false fact2000) (dec_false fact2002) (dec_false fact2006) (dec_false
    fact2007) (dec_false fact2008) (dec_false fact2009) (dec_false fact2005) (dec_false fact2004)
    (dec_false fact2011) (dec_true fact1952) (dec_false fact1954) (dec_true fact1956)

/-- Existence of the indicated topological profile. -/
theorem existsRow924 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096063 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KnasterTychonoffPlankBouquet)), inferInstance,
    realises924⟩
-- 110000000011010000000000000101: wedge(long-circle, line-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness959 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LineWithOrigins Bool))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.LineWithOrigins Bool)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool))) := ⟨fact2012, fact2013, fact2014, fact2015,
    fact2016, fact2017, fact2018, fact2019, fact2020, fact2021, fact2022, fact2023, fact2024,
    fact2027, fact2028, fact2029, fact2033, fact2034, fact2035, fact2036, fact2037, fact2038,
    fact2039, fact2040, fact2041, fact2042, fact2043, fact2044, fact2045, fact2046⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises959 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LineWithOrigins Bool)) = (fun i ↦ (671099907
    : Nat).testBit i.val) :=
  Core.mk_realises 671099907 (dec_true fact2012) (dec_true fact2013) (dec_false fact2014)
    (dec_false fact2015) (dec_false fact2016) (dec_false fact2017) (dec_false fact2018) (dec_false
    fact2019) (dec_false fact2020) (dec_false fact2021) (dec_true fact2022) (dec_true fact2023)
    (dec_false fact2024) (dec_true fact2027) (dec_false fact2028) (dec_false fact2029) (dec_false
    fact2033) (dec_false fact2034) (dec_false fact2035) (dec_false fact2036) (dec_false fact2037)
    (dec_false fact2038) (dec_false fact2039) (dec_false fact2040) (dec_false fact2041) (dec_false
    fact2042) (dec_false fact2043) (dec_true fact2044) (dec_false fact2045) (dec_true fact2046)

/-- Existence of the indicated topological profile. -/
theorem existsRow959 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671099907 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LineWithOrigins Bool)), inferInstance, realises959⟩
-- 110000000011011000000000000101: wedge(opc-hewitt-star-doubled-circle, line-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness992 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.LineWithOrigins Bool))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.LineWithOrigins Bool)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool))) := ⟨fact2047, fact2048, fact2049, fact2050,
    fact2051, fact2052, fact2053, fact2054, fact2055, fact2056, fact2057, fact2058, fact2059,
    fact2060, fact2061, fact2062, fact2064, fact2065, fact2066, fact2067, fact2068, fact2069,
    fact2070, fact2071, fact2072, fact2073, fact2074, fact2075, fact2076, fact2077⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises992 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.LineWithOrigins Bool)) = (fun
    i ↦ (671116291 : Nat).testBit i.val) :=
  Core.mk_realises 671116291 (dec_true fact2047) (dec_true fact2048) (dec_false fact2049)
    (dec_false fact2050) (dec_false fact2051) (dec_false fact2052) (dec_false fact2053) (dec_false
    fact2054) (dec_false fact2055) (dec_false fact2056) (dec_true fact2057) (dec_true fact2058)
    (dec_false fact2059) (dec_true fact2060) (dec_true fact2061) (dec_false fact2062) (dec_false
    fact2064) (dec_false fact2065) (dec_false fact2066) (dec_false fact2067) (dec_false fact2068)
    (dec_false fact2069) (dec_false fact2070) (dec_false fact2071) (dec_false fact2072) (dec_false
    fact2073) (dec_false fact2074) (dec_true fact2075) (dec_false fact2076) (dec_true fact2077)

/-- Existence of the indicated topological profile. -/
theorem existsRow992 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116291 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.LineWithOrigins Bool)), inferInstance, realises992⟩
-- 000000000011011100000000000101: wedge(line-two-origins, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1023 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins
    Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) := ⟨fact2078, fact2079, fact2080, fact2081, fact2082, fact2083, fact2084, fact2085,
    fact2086, fact2087, fact2088, fact2089, fact2090, fact2091, fact2092, fact2093, fact2094,
    fact2096, fact2095, fact2097, fact2098, fact2099, fact2100, fact2101, fact2102, fact2103,
    fact2104, fact2105, fact2106, fact2107⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1023 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LineWithOrigins Bool) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))) = (fun i ↦ (671149056 : Nat).testBit i.val) :=
  Core.mk_realises 671149056 (dec_false fact2078) (dec_false fact2079) (dec_false fact2080)
    (dec_false fact2081) (dec_false fact2082) (dec_false fact2083) (dec_false fact2084) (dec_false
    fact2085) (dec_false fact2086) (dec_false fact2087) (dec_true fact2088) (dec_true fact2089)
    (dec_false fact2090) (dec_true fact2091) (dec_true fact2092) (dec_true fact2093) (dec_false
    fact2094) (dec_false fact2096) (dec_false fact2095) (dec_false fact2097) (dec_false fact2098)
    (dec_false fact2099) (dec_false fact2100) (dec_false fact2101) (dec_false fact2102) (dec_false
    fact2103) (dec_false fact2104) (dec_true fact2105) (dec_false fact2106) (dec_true fact2107)

/-- Existence of the indicated topological profile. -/
theorem existsRow1023 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671149056 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LineWithOrigins Bool)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1023⟩
-- 100000000011011100000000000101: wedge(overlapping-interval, line-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1024 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins Bool)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool))) := ⟨fact2108, fact2109, fact2110, fact2111,
    fact2112, fact2113, fact2114, fact2115, fact2116, fact2117, fact2118, fact2119, fact2120,
    fact2121, fact2122, fact2123, fact2125, fact2126, fact2124, fact2127, fact2128, fact2129,
    fact2130, fact2131, fact2132, fact2133, fact2134, fact2135, fact2136, fact2137⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1024 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.LineWithOrigins Bool)) = (fun i ↦
    (671149057 : Nat).testBit i.val) :=
  Core.mk_realises 671149057 (dec_true fact2108) (dec_false fact2109) (dec_false fact2110)
    (dec_false fact2111) (dec_false fact2112) (dec_false fact2113) (dec_false fact2114) (dec_false
    fact2115) (dec_false fact2116) (dec_false fact2117) (dec_true fact2118) (dec_true fact2119)
    (dec_false fact2120) (dec_true fact2121) (dec_true fact2122) (dec_true fact2123) (dec_false
    fact2125) (dec_false fact2126) (dec_false fact2124) (dec_false fact2127) (dec_false fact2128)
    (dec_false fact2129) (dec_false fact2130) (dec_false fact2131) (dec_false fact2132) (dec_false
    fact2133) (dec_false fact2134) (dec_true fact2135) (dec_false fact2136) (dec_true fact2137)

/-- Existence of the indicated topological profile. -/
theorem existsRow1024 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671149057 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.LineWithOrigins Bool)), inferInstance, realises1024⟩
-- 110000000011011100000000000101: line-two-origins

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1025 : (T0Space (TopologyByExample.LineWithOrigins Bool)) ∧ (T1Space
    (TopologyByExample.LineWithOrigins Bool)) ∧ (¬(T2Space (TopologyByExample.LineWithOrigins
    Bool))) ∧ (¬(T25Space (TopologyByExample.LineWithOrigins Bool))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.LineWithOrigins Bool))) ∧
    (¬(RegularSpace (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(NormalSpace (TopologyByExample.LineWithOrigins
    Bool))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.LineWithOrigins Bool))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.LineWithOrigins Bool))) ∧ (PreconnectedSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (LocallyConnectedSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(DiscreteTopology
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.LineWithOrigins Bool))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.LineWithOrigins Bool)) ∧ (¬(CompactSpace (TopologyByExample.LineWithOrigins
    Bool))) ∧ (ParacompactSpace (TopologyByExample.LineWithOrigins Bool)) := ⟨fact1851, fact1848,
    fact1856, fact1858, fact1860, fact1863, fact1865, fact1869, fact1871, fact1873, fact1867,
    fact1854, fact1855, fact2026, fact2025, fact1868, fact2030, fact2031, fact1887, fact1882,
    fact1889, fact1891, fact1895, fact1897, fact1899, fact1901, fact1903, fact1905, fact1908,
    fact1910⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1025 : Core.studyRow (TopologyByExample.LineWithOrigins Bool) = (fun i ↦
    (671149059 : Nat).testBit i.val) :=
  Core.mk_realises 671149059 (dec_true fact1851) (dec_true fact1848) (dec_false fact1856)
    (dec_false fact1858) (dec_false fact1860) (dec_false fact1863) (dec_false fact1865) (dec_false
    fact1869) (dec_false fact1871) (dec_false fact1873) (dec_true fact1867) (dec_true fact1854)
    (dec_false fact1855) (dec_true fact2026) (dec_true fact2025) (dec_true fact1868) (dec_false
    fact2030) (dec_false fact2031) (dec_false fact1887) (dec_false fact1882) (dec_false fact1889)
    (dec_false fact1891) (dec_false fact1895) (dec_false fact1897) (dec_false fact1899) (dec_false
    fact1901) (dec_false fact1903) (dec_true fact1905) (dec_false fact1908) (dec_true fact1910)

/-- Existence of the indicated topological profile. -/
theorem existsRow1025 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671149059 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LineWithOrigins Bool), inferInstance, realises1025⟩
-- 100000010010000011000000000101: wedge(sierpinski-space, knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1040 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact2138, fact2139, fact2140, fact2141,
    fact2142, fact2143, fact2144, fact2145, fact2146, fact2147, fact2148, fact2149, fact2150,
    fact2151, fact2152, fact2154, fact2156, fact2155, fact2157, fact2158, fact2159, fact2161,
    fact2163, fact2165, fact2166, fact2167, fact2168, fact2169, fact2170, fact2171⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1040 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦ (671286401 : Nat).testBit i.val)
    :=
  Core.mk_realises 671286401 (dec_true fact2138) (dec_false fact2139) (dec_false fact2140)
    (dec_false fact2141) (dec_false fact2142) (dec_false fact2143) (dec_false fact2144) (dec_true
    fact2145) (dec_false fact2146) (dec_false fact2147) (dec_true fact2148) (dec_false fact2149)
    (dec_false fact2150) (dec_false fact2151) (dec_false fact2152) (dec_false fact2154) (dec_true
    fact2156) (dec_true fact2155) (dec_false fact2157) (dec_false fact2158) (dec_false fact2159)
    (dec_false fact2161) (dec_false fact2163) (dec_false fact2165) (dec_false fact2166) (dec_false
    fact2167) (dec_false fact2168) (dec_true fact2169) (dec_false fact2170) (dec_true fact2171)

/-- Existence of the indicated topological profile. -/
theorem existsRow1040 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671286401 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.KnasterTychonoffPlankBouquet)),
    inferInstance, realises1040⟩
-- 100000011010000011000000000101: wedge(knaster-kuratowski-fan, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1041 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (Prop)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (Prop))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧
    (TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan)
    (Prop))) := ⟨fact2172, fact2173, fact2174, fact2175, fact2176, fact2177, fact2178, fact2179,
    fact2180, fact2181, fact2182, fact2183, fact2184, fact2185, fact2186, fact2187, fact2189,
    fact2188, fact2190, fact2191, fact2192, fact2193, fact2194, fact2195, fact2196, fact2197,
    fact2198, fact2199, fact2200, fact2201⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1041 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KnasterKuratowskiFan) (Prop)) = (fun i ↦ (671286657 : Nat).testBit i.val) :=
  Core.mk_realises 671286657 (dec_true fact2172) (dec_false fact2173) (dec_false fact2174)
    (dec_false fact2175) (dec_false fact2176) (dec_false fact2177) (dec_false fact2178) (dec_true
    fact2179) (dec_true fact2180) (dec_false fact2181) (dec_true fact2182) (dec_false fact2183)
    (dec_false fact2184) (dec_false fact2185) (dec_false fact2186) (dec_false fact2187) (dec_true
    fact2189) (dec_true fact2188) (dec_false fact2190) (dec_false fact2191) (dec_false fact2192)
    (dec_false fact2193) (dec_false fact2194) (dec_false fact2195) (dec_false fact2196) (dec_false
    fact2197) (dec_false fact2198) (dec_true fact2199) (dec_false fact2200) (dec_true fact2201)

/-- Existence of the indicated topological profile. -/
theorem existsRow1041 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671286657 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KnasterKuratowskiFan) (Prop)),
    inferInstance, realises1041⟩
-- 111111110000000000010000000101: sum( knaster-tychonoff-plank-bouquet,
--   knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1074 : (T0Space ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T1Space
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T2Space
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T25Space
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KnasterTychonoffPlankBouquet)
    ⊕ (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (RegularSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (NormalSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterTychonoffPlankBouquet)
    ⊕ (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterTychonoffPlankBouquet)
    ⊕ (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (ParacompactSpace
    ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact2202, fact2203, fact2204, fact2205,
    fact2206, fact2207, fact2208, fact2209, fact2210, fact2211, fact2212, fact2213, fact2214,
    fact2215, fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223,
    fact2224, fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2231⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1074 : Core.studyRow ((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦ (671613183 : Nat).testBit i.val)
    :=
  Core.mk_realises 671613183 (dec_true fact2202) (dec_true fact2203) (dec_true fact2204) (dec_true
    fact2205) (dec_true fact2206) (dec_true fact2207) (dec_true fact2208) (dec_true fact2209)
    (dec_false fact2210) (dec_false fact2211) (dec_false fact2212) (dec_false fact2213) (dec_false
    fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217) (dec_false fact2218)
    (dec_false fact2219) (dec_false fact2220) (dec_true fact2221) (dec_false fact2222) (dec_false
    fact2223) (dec_false fact2224) (dec_false fact2225) (dec_false fact2226) (dec_false fact2227)
    (dec_false fact2228) (dec_true fact2229) (dec_false fact2230) (dec_true fact2231)

/-- Existence of the indicated topological profile. -/
theorem existsRow1074 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671613183 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterTychonoffPlankBouquet) ⊕
    (TopologyByExample.KnasterTychonoffPlankBouquet)), inferInstance, realises1074⟩
-- 111111111000000000010000000101: sum( knaster-omega-one-plus-one-bouquet,
--   knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1075 : (T0Space ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T1Space
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T2Space
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T25Space
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (RegularSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (NormalSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KnasterOmegaOnePlusOneBouquet)
    ⊕ (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterOmegaOnePlusOneBouquet)
    ⊕ (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (ParacompactSpace
    ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) := ⟨fact2232, fact2233, fact2234, fact2235,
    fact2236, fact2237, fact2238, fact2239, fact2240, fact2241, fact2242, fact2243, fact2244,
    fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251, fact2252, fact2253,
    fact2254, fact2255, fact2256, fact2257, fact2258, fact2259, fact2260, fact2261⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1075 : Core.studyRow ((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) = (fun i ↦ (671613439 : Nat).testBit i.val)
    :=
  Core.mk_realises 671613439 (dec_true fact2232) (dec_true fact2233) (dec_true fact2234) (dec_true
    fact2235) (dec_true fact2236) (dec_true fact2237) (dec_true fact2238) (dec_true fact2239)
    (dec_true fact2240) (dec_false fact2241) (dec_false fact2242) (dec_false fact2243) (dec_false
    fact2244) (dec_false fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false fact2248)
    (dec_false fact2249) (dec_false fact2250) (dec_true fact2251) (dec_false fact2252) (dec_false
    fact2253) (dec_false fact2254) (dec_false fact2255) (dec_false fact2256) (dec_false fact2257)
    (dec_false fact2258) (dec_true fact2259) (dec_false fact2260) (dec_true fact2261)

/-- Existence of the indicated topological profile. -/
theorem existsRow1075 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671613439 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterOmegaOnePlusOneBouquet) ⊕
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)), inferInstance, realises1075⟩
-- 111111110010000000010000000101: pathless-cone(knaster-tychonoff-plank-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1078 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (NormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)))) ∧
    (ParacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet))) := ⟨fact2262, fact2263, fact2264, fact2265,
    fact2266, fact2267, fact2268, fact2270, fact2271, fact2272, fact2273, fact2277, fact2278,
    fact2279, fact2280, fact2281, fact2275, fact2282, fact2286, fact2274, fact2289, fact2290,
    fact2292, fact2293, fact2288, fact2294, fact2295, fact2296, fact2297, fact2269⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1078 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.KnasterTychonoffPlankBouquet)) = (fun i ↦ (671614207 : Nat).testBit i.val)
    :=
  Core.mk_realises 671614207 (dec_true fact2262) (dec_true fact2263) (dec_true fact2264) (dec_true
    fact2265) (dec_true fact2266) (dec_true fact2267) (dec_true fact2268) (dec_true fact2270)
    (dec_false fact2271) (dec_false fact2272) (dec_true fact2273) (dec_false fact2277) (dec_false
    fact2278) (dec_false fact2279) (dec_false fact2280) (dec_false fact2281) (dec_false fact2275)
    (dec_false fact2282) (dec_false fact2286) (dec_true fact2274) (dec_false fact2289) (dec_false
    fact2290) (dec_false fact2292) (dec_false fact2293) (dec_false fact2288) (dec_false fact2294)
    (dec_false fact2295) (dec_true fact2296) (dec_false fact2297) (dec_true fact2269)

/-- Existence of the indicated topological profile. -/
theorem existsRow1078 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671614207 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.KnasterTychonoffPlankBouquet)),
    inferInstance, realises1078⟩
-- 111111111010000000010000000101: wedge( bernstein-connected-set,
--   knaster-omega-one-plus-one-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1079 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)))
    := ⟨fact2298, fact2299, fact2300, fact2301, fact2302, fact2303, fact2304, fact2305, fact2306,
    fact2307, fact2308, fact2309, fact2310, fact2311, fact2312, fact2313, fact2314, fact2315,
    fact2316, fact2317, fact2318, fact2319, fact2320, fact2321, fact2322, fact2323, fact2324,
    fact2325, fact2326, fact2327⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1079 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KnasterOmegaOnePlusOneBouquet)) =
    (fun i ↦ (671614463 : Nat).testBit i.val) :=
  Core.mk_realises 671614463 (dec_true fact2298) (dec_true fact2299) (dec_true fact2300) (dec_true
    fact2301) (dec_true fact2302) (dec_true fact2303) (dec_true fact2304) (dec_true fact2305)
    (dec_true fact2306) (dec_false fact2307) (dec_true fact2308) (dec_false fact2309) (dec_false
    fact2310) (dec_false fact2311) (dec_false fact2312) (dec_false fact2313) (dec_false fact2314)
    (dec_false fact2315) (dec_false fact2316) (dec_true fact2317) (dec_false fact2318) (dec_false
    fact2319) (dec_false fact2320) (dec_false fact2321) (dec_false fact2322) (dec_false fact2323)
    (dec_false fact2324) (dec_true fact2325) (dec_false fact2326) (dec_true fact2327)

/-- Existence of the indicated topological profile. -/
theorem existsRow1079 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671614463 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KnasterOmegaOnePlusOneBouquet)), inferInstance, realises1079⟩
-- 111111110000010000010000000101: sum( product( lexicographic-hilbert-cube,
--   lexicographic-hilbert-cube), discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1082 : (T0Space (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (T1Space
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ))) ∧ (T2Space (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (T25Space
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ))) ∧ (RegularSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (CompletelyRegularSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ))) ∧ (NormalSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (¬(CompletelyNormalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(PerfectlyNormalSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧ (¬(PreconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (LocallyConnectedSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (¬(LocallyPathConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace (((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (¬(TotallyDisconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TotallySeparatedSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧ (¬(ZeroDimensionalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) ∧ (¬(CompactSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ (ℕ)))) ∧ (ParacompactSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ))) := ⟨fact2328, fact2329, fact2330,
    fact2331, fact2332, fact2333, fact2334, fact2335, fact2336, fact2339, fact2342, fact2343,
    fact2344, fact2345, fact2348, fact2350, fact2351, fact2353, fact2354, fact2355, fact2357,
    fact2360, fact2364, fact2369, fact2371, fact2373, fact2376, fact2377, fact2378, fact2381⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1082 : Core.studyRow (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ (ℕ)) = (fun i ↦ (671621375 : Nat).testBit
    i.val) :=
  Core.mk_realises 671621375 (dec_true fact2328) (dec_true fact2329) (dec_true fact2330) (dec_true
    fact2331) (dec_true fact2332) (dec_true fact2333) (dec_true fact2334) (dec_true fact2335)
    (dec_false fact2336) (dec_false fact2339) (dec_false fact2342) (dec_false fact2343) (dec_false
    fact2344) (dec_true fact2345) (dec_false fact2348) (dec_false fact2350) (dec_false fact2351)
    (dec_false fact2353) (dec_false fact2354) (dec_true fact2355) (dec_false fact2357) (dec_false
    fact2360) (dec_false fact2364) (dec_false fact2369) (dec_false fact2371) (dec_false fact2373)
    (dec_false fact2376) (dec_true fact2377) (dec_false fact2378) (dec_true fact2381)

/-- Existence of the indicated topological profile. -/
theorem existsRow1082 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671621375 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)) ⊕
    (ℕ)), inferInstance, realises1082⟩
-- 111111111000010000010000000101: sum(discrete-naturals, lexicographic-hilbert-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1083 : (T0Space ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube))) ∧ (T1Space
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube))) ∧ (T2Space ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T25Space ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube))) ∧ (RegularSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (CompletelyRegularSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (NormalSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (CompletelyNormalSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(PerfectlyNormalSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(PreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(LocallyPathConnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(TotallyDisconnectedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(ZeroDimensionalSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(DiscreteTopology ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (ParacompactSpace ((ℕ) ⊕
    (TopologyByExample.LexicographicHilbertCube))) := ⟨fact2382, fact2383, fact2384, fact2385,
    fact2386, fact2387, fact2388, fact2389, fact2390, fact2391, fact2392, fact2393, fact2394,
    fact2395, fact2396, fact2398, fact2399, fact2400, fact2401, fact2402, fact2403, fact2404,
    fact2405, fact2406, fact2407, fact2408, fact2409, fact2410, fact2411, fact2412⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1083 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)) = (fun i
    ↦ (671621631 : Nat).testBit i.val) :=
  Core.mk_realises 671621631 (dec_true fact2382) (dec_true fact2383) (dec_true fact2384) (dec_true
    fact2385) (dec_true fact2386) (dec_true fact2387) (dec_true fact2388) (dec_true fact2389)
    (dec_true fact2390) (dec_false fact2391) (dec_false fact2392) (dec_false fact2393) (dec_false
    fact2394) (dec_true fact2395) (dec_false fact2396) (dec_false fact2398) (dec_false fact2399)
    (dec_false fact2400) (dec_false fact2401) (dec_true fact2402) (dec_false fact2403) (dec_false
    fact2404) (dec_false fact2405) (dec_false fact2406) (dec_false fact2407) (dec_false fact2408)
    (dec_false fact2409) (dec_true fact2410) (dec_false fact2411) (dec_true fact2412)

/-- Existence of the indicated topological profile. -/
theorem existsRow1083 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671621631 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.LexicographicHilbertCube)), inferInstance, realises1083⟩
-- 111111110010010000010000000101: product(lexicographic-hilbert-cube, bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1086 : (T0Space ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T1Space
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (T2Space ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T25Space
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (RegularSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyRegularSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (NormalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (PreconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(CompactSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (ParacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier))) :=
    ⟨fact2413, fact2414, fact2415, fact2416, fact2417, fact2418, fact2419, fact2421, fact2423,
    fact2425, fact2426, fact2427, fact2428, fact2429, fact2430, fact2431, fact2432, fact2433,
    fact2434, fact2435, fact2436, fact2437, fact2438, fact2439, fact2440, fact2441, fact2442,
    fact2443, fact2444, fact2420⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1086 : Core.studyRow ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (671622399 : Nat).testBit i.val) :=
  Core.mk_realises 671622399 (dec_true fact2413) (dec_true fact2414) (dec_true fact2415) (dec_true
    fact2416) (dec_true fact2417) (dec_true fact2418) (dec_true fact2419) (dec_true fact2421)
    (dec_false fact2423) (dec_false fact2425) (dec_true fact2426) (dec_false fact2427) (dec_false
    fact2428) (dec_true fact2429) (dec_false fact2430) (dec_false fact2431) (dec_false fact2432)
    (dec_false fact2433) (dec_false fact2434) (dec_true fact2435) (dec_false fact2436) (dec_false
    fact2437) (dec_false fact2438) (dec_false fact2439) (dec_false fact2440) (dec_false fact2441)
    (dec_false fact2442) (dec_true fact2443) (dec_false fact2444) (dec_true fact2420)

/-- Existence of the indicated topological profile. -/
theorem existsRow1086 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671622399 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.BernsteinPlane.carrier)),
    inferInstance, realises1086⟩
-- 111111111010010000010000000101: wedge(bernstein-connected-set, lexicographic-hilbert-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1087 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube))) := ⟨fact2445, fact2446, fact2447, fact2448,
    fact2449, fact2450, fact2451, fact2452, fact2453, fact2454, fact2455, fact2456, fact2457,
    fact2458, fact2459, fact2460, fact2462, fact2463, fact2464, fact2465, fact2466, fact2467,
    fact2468, fact2469, fact2470, fact2471, fact2472, fact2473, fact2474, fact2475⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1087 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.LexicographicHilbertCube)) = (fun
    i ↦ (671622655 : Nat).testBit i.val) :=
  Core.mk_realises 671622655 (dec_true fact2445) (dec_true fact2446) (dec_true fact2447) (dec_true
    fact2448) (dec_true fact2449) (dec_true fact2450) (dec_true fact2451) (dec_true fact2452)
    (dec_true fact2453) (dec_false fact2454) (dec_true fact2455) (dec_false fact2456) (dec_false
    fact2457) (dec_true fact2458) (dec_false fact2459) (dec_false fact2460) (dec_false fact2462)
    (dec_false fact2463) (dec_false fact2464) (dec_true fact2465) (dec_false fact2466) (dec_false
    fact2467) (dec_false fact2468) (dec_false fact2469) (dec_false fact2470) (dec_false fact2471)
    (dec_false fact2472) (dec_true fact2473) (dec_false fact2474) (dec_true fact2475)

/-- Existence of the indicated topological profile. -/
theorem existsRow1087 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671622655 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.LexicographicHilbertCube)), inferInstance, realises1087⟩
-- 111111110010000011010000000101: knaster-tychonoff-plank-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1094 : (T0Space TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (T1Space
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (T2Space
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (T25Space
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (RegularSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (NormalSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet) ∧
    (TopologyByExample.HasDispersionPoint TopologyByExample.KnasterTychonoffPlankBouquet) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(DiscreteTopology TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.KnasterTychonoffPlankBouquet)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) ∧ (¬(CompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet)) ∧ (ParacompactSpace
    TopologyByExample.KnasterTychonoffPlankBouquet) := ⟨fact1583, fact1580, fact1579, fact1994,
    fact1993, fact1641, fact1640, fact1591, fact1600, fact1605, fact1597, fact1608, fact1650,
    fact1652, fact1603, fact2153, fact1596, fact1595, fact1617, fact1599, fact1630, fact2160,
    fact2162, fact2164, fact1602, fact2003, fact2010, fact1627, fact1631, fact1633⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1094 : Core.studyRow (TopologyByExample.KnasterTychonoffPlankBouquet) = (fun i ↦
    (671810815 : Nat).testBit i.val) :=
  Core.mk_realises 671810815 (dec_true fact1583) (dec_true fact1580) (dec_true fact1579) (dec_true
    fact1994) (dec_true fact1993) (dec_true fact1641) (dec_true fact1640) (dec_true fact1591)
    (dec_false fact1600) (dec_false fact1605) (dec_true fact1597) (dec_false fact1608) (dec_false
    fact1650) (dec_false fact1652) (dec_false fact1603) (dec_false fact2153) (dec_true fact1596)
    (dec_true fact1595) (dec_false fact1617) (dec_true fact1599) (dec_false fact1630) (dec_false
    fact2160) (dec_false fact2162) (dec_false fact2164) (dec_false fact1602) (dec_false fact2003)
    (dec_false fact2010) (dec_true fact1627) (dec_false fact1631) (dec_true fact1633)

/-- Existence of the indicated topological profile. -/
theorem existsRow1094 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671810815 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterTychonoffPlankBouquet), inferInstance, realises1094⟩
-- 111111111010000011010000000101: knaster-omega-one-plus-one-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1095 : (T0Space TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (T1Space
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (T2Space
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (T25Space
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet)
    ∧ (RegularSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (NormalSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (CompletelyNormalSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (PreconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧
    (TopologyByExample.HasDispersionPoint TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet) ∧
    (¬(CompactSpace TopologyByExample.KnasterOmegaOnePlusOneBouquet)) ∧ (ParacompactSpace
    TopologyByExample.KnasterOmegaOnePlusOneBouquet) := ⟨fact1302, fact1299, fact1298, fact1311,
    fact1310, fact1314, fact1309, fact1307, fact1306, fact1319, fact1323, fact1747, fact1749,
    fact1329, fact1754, fact1756, fact1322, fact1321, fact1761, fact1337, fact1764, fact1766,
    fact1768, fact1770, fact1753, fact1752, fact1774, fact1348, fact1777, fact1346⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1095 : Core.studyRow (TopologyByExample.KnasterOmegaOnePlusOneBouquet) = (fun i ↦
    (671811071 : Nat).testBit i.val) :=
  Core.mk_realises 671811071 (dec_true fact1302) (dec_true fact1299) (dec_true fact1298) (dec_true
    fact1311) (dec_true fact1310) (dec_true fact1314) (dec_true fact1309) (dec_true fact1307)
    (dec_true fact1306) (dec_false fact1319) (dec_true fact1323) (dec_false fact1747) (dec_false
    fact1749) (dec_false fact1329) (dec_false fact1754) (dec_false fact1756) (dec_true fact1322)
    (dec_true fact1321) (dec_false fact1761) (dec_true fact1337) (dec_false fact1764) (dec_false
    fact1766) (dec_false fact1768) (dec_false fact1770) (dec_false fact1753) (dec_false fact1752)
    (dec_false fact1774) (dec_true fact1348) (dec_false fact1777) (dec_true fact1346)

/-- Existence of the indicated topological profile. -/
theorem existsRow1095 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671811071 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterOmegaOnePlusOneBouquet), inferInstance, realises1095⟩
-- 111111111110000000000000010101: wedge(unit-interval, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1135 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan))) := ⟨fact2476, fact2477, fact2478, fact2479,
    fact2480, fact2481, fact2482, fact2483, fact2484, fact2485, fact2486, fact2487, fact2488,
    fact2489, fact2490, fact2491, fact2493, fact2494, fact2495, fact2492, fact2496, fact2497,
    fact2498, fact2499, fact2500, fact2501, fact2502, fact2503, fact2504, fact2505⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1135 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (704645119 : Nat).testBit i.val) :=
  Core.mk_realises 704645119 (dec_true fact2476) (dec_true fact2477) (dec_true fact2478) (dec_true
    fact2479) (dec_true fact2480) (dec_true fact2481) (dec_true fact2482) (dec_true fact2483)
    (dec_true fact2484) (dec_true fact2485) (dec_true fact2486) (dec_false fact2487) (dec_false
    fact2488) (dec_false fact2489) (dec_false fact2490) (dec_false fact2491) (dec_false fact2493)
    (dec_false fact2494) (dec_false fact2495) (dec_false fact2492) (dec_false fact2496) (dec_false
    fact2497) (dec_false fact2498) (dec_false fact2499) (dec_false fact2500) (dec_true fact2501)
    (dec_false fact2502) (dec_true fact2503) (dec_false fact2504) (dec_true fact2505)

/-- Existence of the indicated topological profile. -/
theorem existsRow1135 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704645119 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.KnasterKuratowskiFan)),
    inferInstance, realises1135⟩
-- 111111111100000000010000010101: sum(knaster-kuratowski-fan, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1142 : (T0Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space ((TopologyByExample.KnasterKuratowskiFan)
    ⊕ (TopologyByExample.KnasterKuratowskiFan))) ∧ (T2Space
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan))) ∧
    (T25Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan))) ∧
    (RegularSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan))) ∧
    (NormalSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (ParacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan))) := ⟨fact2506, fact2507, fact2508, fact2509,
    fact2510, fact2511, fact2512, fact2513, fact2514, fact2515, fact2516, fact2517, fact2518,
    fact2519, fact2520, fact2521, fact2522, fact2523, fact2524, fact2525, fact2526, fact2527,
    fact2528, fact2529, fact2530, fact2531, fact2532, fact2533, fact2534, fact2535⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1142 : Core.studyRow ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (705168383 : Nat).testBit i.val) :=
  Core.mk_realises 705168383 (dec_true fact2506) (dec_true fact2507) (dec_true fact2508) (dec_true
    fact2509) (dec_true fact2510) (dec_true fact2511) (dec_true fact2512) (dec_true fact2513)
    (dec_true fact2514) (dec_true fact2515) (dec_false fact2516) (dec_false fact2517) (dec_false
    fact2518) (dec_false fact2519) (dec_false fact2520) (dec_false fact2521) (dec_false fact2522)
    (dec_false fact2523) (dec_false fact2524) (dec_true fact2525) (dec_false fact2526) (dec_false
    fact2527) (dec_false fact2528) (dec_false fact2529) (dec_false fact2530) (dec_true fact2531)
    (dec_false fact2532) (dec_true fact2533) (dec_false fact2534) (dec_true fact2535)

/-- Existence of the indicated topological profile. -/
theorem existsRow1142 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (705168383 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.KnasterKuratowskiFan)),
    inferInstance, realises1142⟩
-- 111111111110000000010000010101: product(knaster-kuratowski-fan, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1143 : (T0Space ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space ((TopologyByExample.KnasterKuratowskiFan)
    × (TopologyByExample.KnasterKuratowskiFan))) ∧ (T2Space
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan))) ∧
    (T25Space ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan))) ∧
    (RegularSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan))) ∧
    (NormalSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (PreconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (ParacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan))) := ⟨fact2536, fact2537, fact2538, fact2539,
    fact2540, fact2541, fact2542, fact2545, fact2548, fact2547, fact2549, fact2550, fact2551,
    fact2552, fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560,
    fact2561, fact2562, fact2563, fact2546, fact2564, fact2566, fact2567, fact2568⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1143 : Core.studyRow ((TopologyByExample.KnasterKuratowskiFan) ×
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (705169407 : Nat).testBit i.val) :=
  Core.mk_realises 705169407 (dec_true fact2536) (dec_true fact2537) (dec_true fact2538) (dec_true
    fact2539) (dec_true fact2540) (dec_true fact2541) (dec_true fact2542) (dec_true fact2545)
    (dec_true fact2548) (dec_true fact2547) (dec_true fact2549) (dec_false fact2550) (dec_false
    fact2551) (dec_false fact2552) (dec_false fact2553) (dec_false fact2554) (dec_false fact2555)
    (dec_false fact2556) (dec_false fact2557) (dec_true fact2558) (dec_false fact2559) (dec_false
    fact2560) (dec_false fact2561) (dec_false fact2562) (dec_false fact2563) (dec_true fact2546)
    (dec_false fact2564) (dec_true fact2566) (dec_false fact2567) (dec_true fact2568)

/-- Existence of the indicated topological profile. -/
theorem existsRow1143 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (705169407 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterKuratowskiFan) × (TopologyByExample.KnasterKuratowskiFan)),
    inferInstance, realises1143⟩
-- 111111111110000011010000010101: knaster-kuratowski-fan

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1146 : (T0Space TopologyByExample.KnasterKuratowskiFan) ∧ (T1Space
    TopologyByExample.KnasterKuratowskiFan) ∧ (T2Space TopologyByExample.KnasterKuratowskiFan) ∧
    (T25Space TopologyByExample.KnasterKuratowskiFan) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KnasterKuratowskiFan) ∧
    (RegularSpace TopologyByExample.KnasterKuratowskiFan) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (NormalSpace TopologyByExample.KnasterKuratowskiFan)
    ∧ (CompletelyNormalSpace TopologyByExample.KnasterKuratowskiFan) ∧ (PerfectlyNormalSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (PreconnectedSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterKuratowskiFan) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterKuratowskiFan)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterKuratowskiFan) ∧ (¬(CompactSpace
    TopologyByExample.KnasterKuratowskiFan)) ∧ (ParacompactSpace
    TopologyByExample.KnasterKuratowskiFan) := ⟨Shared00.fact570, Shared00.fact551,
    Shared00.fact548, Shared00.fact573, Shared00.fact559, Shared00.fact566, Shared00.fact553,
    Shared00.fact549, Shared00.fact546, Shared00.fact545, Shared00.fact554, Shared00.fact565,
    Shared00.fact540, Shared00.fact537, Shared00.fact562, Shared00.fact563, Shared00.fact536,
    Shared00.fact535, Shared00.fact569, Shared00.fact550, Shared00.fact571, Shared00.fact572,
    Shared00.fact575, Shared00.fact568, Shared00.fact538, Shared00.fact544, Shared00.fact543,
    Shared00.fact556, Shared00.fact542, Shared00.fact547⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1146 : Core.studyRow (TopologyByExample.KnasterKuratowskiFan) = (fun i ↦
    (705366015 : Nat).testBit i.val) :=
  Core.mk_realises 705366015 (dec_true Shared00.fact570) (dec_true Shared00.fact551) (dec_true
    Shared00.fact548) (dec_true Shared00.fact573) (dec_true Shared00.fact559) (dec_true
    Shared00.fact566) (dec_true Shared00.fact553) (dec_true Shared00.fact549) (dec_true
    Shared00.fact546) (dec_true Shared00.fact545) (dec_true Shared00.fact554) (dec_false
    Shared00.fact565) (dec_false Shared00.fact540) (dec_false Shared00.fact537) (dec_false
    Shared00.fact562) (dec_false Shared00.fact563) (dec_true Shared00.fact536) (dec_true
    Shared00.fact535) (dec_false Shared00.fact569) (dec_true Shared00.fact550) (dec_false
    Shared00.fact571) (dec_false Shared00.fact572) (dec_false Shared00.fact575) (dec_false
    Shared00.fact568) (dec_false Shared00.fact538) (dec_true Shared00.fact544) (dec_false
    Shared00.fact543) (dec_true Shared00.fact556) (dec_false Shared00.fact542) (dec_true
    Shared00.fact547)

/-- Existence of the indicated topological profile. -/
theorem existsRow1146 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (705366015 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterKuratowskiFan), inferInstance, realises1146⟩
-- 000001111011110000000000000111: indiscrete-loop-blowup(long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1252 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) := ⟨Shared01.fact342, Shared01.fact343,
    Shared01.fact344, Shared01.fact345, Shared01.fact346, Shared01.fact360, Shared01.fact329,
    Shared01.fact354, Shared01.fact327, Shared01.fact351, Shared01.fact335, Shared01.fact358,
    Shared01.fact315, Shared01.fact320, Shared01.fact322, Shared01.fact348, Shared01.fact316,
    fact2569, Shared01.fact362, Shared01.fact363, Shared01.fact364, Shared01.fact365,
    Shared01.fact340, Shared01.fact361, Shared01.fact341, Shared01.fact352, Shared01.fact323,
    Shared01.fact339, Shared01.fact318, Shared01.fact356⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1252 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (939539936 : Nat).testBit i.val) :=
  Core.mk_realises 939539936 (dec_false Shared01.fact342) (dec_false Shared01.fact343) (dec_false
    Shared01.fact344) (dec_false Shared01.fact345) (dec_false Shared01.fact346) (dec_true
    Shared01.fact360) (dec_true Shared01.fact329) (dec_true Shared01.fact354) (dec_true
    Shared01.fact327) (dec_false Shared01.fact351) (dec_true Shared01.fact335) (dec_true
    Shared01.fact358) (dec_true Shared01.fact315) (dec_true Shared01.fact320) (dec_false
    Shared01.fact322) (dec_false Shared01.fact348) (dec_false Shared01.fact316) (dec_false
    fact2569) (dec_false Shared01.fact362) (dec_false Shared01.fact363) (dec_false
    Shared01.fact364) (dec_false Shared01.fact365) (dec_false Shared01.fact340) (dec_false
    Shared01.fact361) (dec_false Shared01.fact341) (dec_false Shared01.fact352) (dec_false
    Shared01.fact323) (dec_true Shared01.fact339) (dec_true Shared01.fact318) (dec_true
    Shared01.fact356)

/-- Existence of the indicated topological profile. -/
theorem existsRow1252 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539936 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)),
    inferInstance, realises1252⟩
-- 100000011011000000100000000111: open-extension(knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1321 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan))) := ⟨fact2570, fact2571, fact2572, fact2573,
    fact2574, fact2575, fact2576, fact2577, fact2578, fact2579, fact2580, fact2581, fact2582,
    fact2583, fact2584, fact2585, fact2589, fact2586, fact2590, fact2591, fact2592, fact2593,
    fact2594, fact2595, fact2596, fact2597, fact2598, fact2600, fact2601, fact2602⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1321 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (939789697 : Nat).testBit i.val) :=
  Core.mk_realises 939789697 (dec_true fact2570) (dec_false fact2571) (dec_false fact2572)
    (dec_false fact2573) (dec_false fact2574) (dec_false fact2575) (dec_false fact2576) (dec_true
    fact2577) (dec_true fact2578) (dec_false fact2579) (dec_true fact2580) (dec_true fact2581)
    (dec_false fact2582) (dec_false fact2583) (dec_false fact2584) (dec_false fact2585) (dec_false
    fact2589) (dec_false fact2586) (dec_true fact2590) (dec_false fact2591) (dec_false fact2592)
    (dec_false fact2593) (dec_false fact2594) (dec_false fact2595) (dec_false fact2596) (dec_false
    fact2597) (dec_false fact2598) (dec_true fact2600) (dec_true fact2601) (dec_true fact2602)

/-- Existence of the indicated topological profile. -/
theorem existsRow1321 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789697 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.KnasterKuratowskiFan)), inferInstance,
    realises1321⟩
-- 111111111010000000010000000111: wedge(lexicographic-hilbert-cube, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1381 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)))
    := ⟨Shared00.fact1121, Shared00.fact1122, Shared00.fact1123, Shared00.fact1126,
    Shared00.fact1112, Shared00.fact1119, Shared00.fact1108, Shared00.fact1118, Shared00.fact1103,
    fact2603, Shared00.fact1109, fact2605, fact2607, Shared00.fact1115, fact2608, fact2609,
    Shared00.fact1099, Shared00.fact1113, fact2613, Shared00.fact1124, fact2614, fact2615,
    fact2616, fact2617, fact2618, fact2619, fact2620, fact2621, fact2622, fact2623⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1381 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LexicographicHilbertCube) (TopologyByExample.PseudoArcConstruction.Space)) =
    (fun i ↦ (940049919 : Nat).testBit i.val) :=
  Core.mk_realises 940049919 (dec_true Shared00.fact1121) (dec_true Shared00.fact1122) (dec_true
    Shared00.fact1123) (dec_true Shared00.fact1126) (dec_true Shared00.fact1112) (dec_true
    Shared00.fact1119) (dec_true Shared00.fact1108) (dec_true Shared00.fact1118) (dec_true
    Shared00.fact1103) (dec_false fact2603) (dec_true Shared00.fact1109) (dec_false fact2605)
    (dec_false fact2607) (dec_false Shared00.fact1115) (dec_false fact2608) (dec_false fact2609)
    (dec_false Shared00.fact1099) (dec_false Shared00.fact1113) (dec_false fact2613) (dec_true
    Shared00.fact1124) (dec_false fact2614) (dec_false fact2615) (dec_false fact2616) (dec_false
    fact2617) (dec_false fact2618) (dec_false fact2619) (dec_false fact2620) (dec_true fact2621)
    (dec_true fact2622) (dec_true fact2623)

/-- Existence of the indicated topological profile. -/
theorem existsRow1381 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940049919 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LexicographicHilbertCube)
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1381⟩
-- 111111110000010000010000000111: sum( product( lexicographic-hilbert-cube,
--   lexicographic-hilbert-cube), product( lexicographic-hilbert-cube, lexicographic-hilbert-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1384 : (T0Space (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T1Space
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T2Space
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T25Space
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (RegularSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (CompletelyRegularSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (NormalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(CompletelyNormalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(PerfectlyNormalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(PreconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (LocallyConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(LocallyPathConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TotallyDisconnectedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TotallySeparatedSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(ZeroDimensionalSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube)
    × (TopologyByExample.LexicographicHilbertCube))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (CompactSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (ParacompactSpace
    (((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))
    ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) := ⟨fact2624, fact2625, fact2626, fact2627,
    fact2628, fact2629, fact2630, fact2631, fact2632, fact2633, fact2634, fact2635, fact2636,
    fact2637, fact2638, fact2639, fact2640, fact2642, fact2643, fact2644, fact2645, fact2646,
    fact2647, fact2648, fact2649, fact2650, fact2651, fact2652, fact2653, fact2654⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1384 : Core.studyRow (((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) = (fun i ↦ (940056831 : Nat).testBit i.val) :=
  Core.mk_realises 940056831 (dec_true fact2624) (dec_true fact2625) (dec_true fact2626) (dec_true
    fact2627) (dec_true fact2628) (dec_true fact2629) (dec_true fact2630) (dec_true fact2631)
    (dec_false fact2632) (dec_false fact2633) (dec_false fact2634) (dec_false fact2635) (dec_false
    fact2636) (dec_true fact2637) (dec_false fact2638) (dec_false fact2639) (dec_false fact2640)
    (dec_false fact2642) (dec_false fact2643) (dec_true fact2644) (dec_false fact2645) (dec_false
    fact2646) (dec_false fact2647) (dec_false fact2648) (dec_false fact2649) (dec_false fact2650)
    (dec_false fact2651) (dec_true fact2652) (dec_true fact2653) (dec_true fact2654)

/-- Existence of the indicated topological profile. -/
theorem existsRow1384 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940056831 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))),
    inferInstance, realises1384⟩
-- 111111111000010000010000000111: sum(lexicographic-hilbert-cube, lexicographic-hilbert-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1385 : (T0Space ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T1Space
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (T2Space ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T25Space
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (RegularSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (NormalSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (CompletelyNormalSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    ∧ (CompactSpace ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube))) ∧ (ParacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)))
    := ⟨fact2655, fact2656, fact2657, fact2658, fact2659, fact2660, fact2661, fact2662, fact2663,
    fact2664, fact2665, fact2666, fact2667, fact2668, fact2669, fact2670, fact2671, fact2672,
    fact2673, fact2674, fact2675, fact2676, fact2677, fact2678, fact2679, fact2680, fact2681,
    fact2682, fact2683, fact2684⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1385 : Core.studyRow ((TopologyByExample.LexicographicHilbertCube) ⊕
    (TopologyByExample.LexicographicHilbertCube)) = (fun i ↦ (940057087 : Nat).testBit i.val) :=
  Core.mk_realises 940057087 (dec_true fact2655) (dec_true fact2656) (dec_true fact2657) (dec_true
    fact2658) (dec_true fact2659) (dec_true fact2660) (dec_true fact2661) (dec_true fact2662)
    (dec_true fact2663) (dec_false fact2664) (dec_false fact2665) (dec_false fact2666) (dec_false
    fact2667) (dec_true fact2668) (dec_false fact2669) (dec_false fact2670) (dec_false fact2671)
    (dec_false fact2672) (dec_false fact2673) (dec_true fact2674) (dec_false fact2675) (dec_false
    fact2676) (dec_false fact2677) (dec_false fact2678) (dec_false fact2679) (dec_false fact2680)
    (dec_false fact2681) (dec_true fact2682) (dec_true fact2683) (dec_true fact2684)

/-- Existence of the indicated topological profile. -/
theorem existsRow1385 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940057087 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LexicographicHilbertCube) ⊕ (TopologyByExample.LexicographicHilbertCube)),
    inferInstance, realises1385⟩
-- 110000000010010000010000000111: product(lexicographic-hilbert-cube, cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1386 : (T0Space ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology
    ℕ))) ∧ (T1Space ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ))) ∧
    (¬(T2Space ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(T25Space ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(RegularSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧ (¬(NormalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology
    ℕ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (PreconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (LocallyConnectedSpace ((TopologyByExample.LexicographicHilbertCube)
    × (CofiniteTopology ℕ))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology
    ℕ)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ))) ∧ (CompactSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ))) ∧ (ParacompactSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ))) := ⟨fact2685, fact2686, fact2688, fact2689, fact2690, fact2691,
    fact2692, fact2693, fact2694, fact2695, fact2696, fact2697, fact2698, fact2699, fact2700,
    fact2701, fact2702, fact2703, fact2704, fact2705, fact2706, fact2707, fact2708, fact2709,
    fact2710, fact2711, fact2712, fact2713, fact2714, fact2715⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1386 : Core.studyRow ((TopologyByExample.LexicographicHilbertCube) ×
    (CofiniteTopology ℕ)) = (fun i ↦ (940057603 : Nat).testBit i.val) :=
  Core.mk_realises 940057603 (dec_true fact2685) (dec_true fact2686) (dec_false fact2688)
    (dec_false fact2689) (dec_false fact2690) (dec_false fact2691) (dec_false fact2692) (dec_false
    fact2693) (dec_false fact2694) (dec_false fact2695) (dec_true fact2696) (dec_false fact2697)
    (dec_false fact2698) (dec_true fact2699) (dec_false fact2700) (dec_false fact2701) (dec_false
    fact2702) (dec_false fact2703) (dec_false fact2704) (dec_true fact2705) (dec_false fact2706)
    (dec_false fact2707) (dec_false fact2708) (dec_false fact2709) (dec_false fact2710) (dec_false
    fact2711) (dec_false fact2712) (dec_true fact2713) (dec_true fact2714) (dec_true fact2715)

/-- Existence of the indicated topological profile. -/
theorem existsRow1386 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940057603 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LexicographicHilbertCube) × (CofiniteTopology ℕ)), inferInstance,
    realises1386⟩
-- 111111110010010000010000000111: product(lexicographic-hilbert-cube, lexicographic-hilbert-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1387 : (T0Space ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T1Space
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (T2Space ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (T25Space
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (RegularSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (NormalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (PreconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    ∧ (CompactSpace ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) ∧ (ParacompactSpace
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    := ⟨Shared02.fact1015, Shared02.fact1016, Shared02.fact1012, Shared02.fact1019,
    Shared02.fact1004, Shared02.fact1014, Shared02.fact995, Shared02.fact1013, Shared02.fact989,
    fact2338, Shared02.fact997, fact2716, fact2717, Shared02.fact1011, fact2347, fact2349,
    Shared02.fact977, Shared02.fact1010, fact2718, Shared02.fact1017, fact2356, fact2359, fact2363,
    fact2368, fact2370, fact2372, fact2375, Shared02.fact1001, Shared02.fact980, fact2380⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1387 : Core.studyRow ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)) = (fun i ↦ (940057855 : Nat).testBit i.val) :=
  Core.mk_realises 940057855 (dec_true Shared02.fact1015) (dec_true Shared02.fact1016) (dec_true
    Shared02.fact1012) (dec_true Shared02.fact1019) (dec_true Shared02.fact1004) (dec_true
    Shared02.fact1014) (dec_true Shared02.fact995) (dec_true Shared02.fact1013) (dec_false
    Shared02.fact989) (dec_false fact2338) (dec_true Shared02.fact997) (dec_false fact2716)
    (dec_false fact2717) (dec_true Shared02.fact1011) (dec_false fact2347) (dec_false fact2349)
    (dec_false Shared02.fact977) (dec_false Shared02.fact1010) (dec_false fact2718) (dec_true
    Shared02.fact1017) (dec_false fact2356) (dec_false fact2359) (dec_false fact2363) (dec_false
    fact2368) (dec_false fact2370) (dec_false fact2372) (dec_false fact2375) (dec_true
    Shared02.fact1001) (dec_true Shared02.fact980) (dec_true fact2380)

/-- Existence of the indicated topological profile. -/
theorem existsRow1387 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940057855 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)),
    inferInstance, realises1387⟩
-- 111111111010010000010000000111: lexicographic-hilbert-cube

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1388 : (T0Space TopologyByExample.LexicographicHilbertCube) ∧ (T1Space
    TopologyByExample.LexicographicHilbertCube) ∧ (T2Space
    TopologyByExample.LexicographicHilbertCube) ∧ (T25Space
    TopologyByExample.LexicographicHilbertCube) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (RegularSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (CompletelyRegularSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (NormalSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (CompletelyNormalSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (PreconnectedSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (LocallyConnectedSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(DiscreteTopology
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LexicographicHilbertCube)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (CompactSpace
    TopologyByExample.LexicographicHilbertCube) ∧ (ParacompactSpace
    TopologyByExample.LexicographicHilbertCube) := ⟨Shared02.fact1002, Shared02.fact971,
    Shared02.fact991, Shared02.fact1018, Shared02.fact1003, Shared02.fact993, Shared02.fact994,
    Shared00.fact609, Shared00.fact590, Shared02.fact984, Shared02.fact996, fact2604, fact2606,
    Shared02.fact972, fact2346, fact2397, Shared02.fact975, Shared00.fact603, fact2612,
    Shared02.fact970, Shared02.fact1007, fact2358, fact2362, fact2367, Shared02.fact988,
    Shared02.fact987, fact2374, Shared02.fact1000, Shared02.fact979, fact2379⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1388 : Core.studyRow (TopologyByExample.LexicographicHilbertCube) = (fun i ↦
    (940058111 : Nat).testBit i.val) :=
  Core.mk_realises 940058111 (dec_true Shared02.fact1002) (dec_true Shared02.fact971) (dec_true
    Shared02.fact991) (dec_true Shared02.fact1018) (dec_true Shared02.fact1003) (dec_true
    Shared02.fact993) (dec_true Shared02.fact994) (dec_true Shared00.fact609) (dec_true
    Shared00.fact590) (dec_false Shared02.fact984) (dec_true Shared02.fact996) (dec_false fact2604)
    (dec_false fact2606) (dec_true Shared02.fact972) (dec_false fact2346) (dec_false fact2397)
    (dec_false Shared02.fact975) (dec_false Shared00.fact603) (dec_false fact2612) (dec_true
    Shared02.fact970) (dec_false Shared02.fact1007) (dec_false fact2358) (dec_false fact2362)
    (dec_false fact2367) (dec_false Shared02.fact988) (dec_false Shared02.fact987) (dec_false
    fact2374) (dec_true Shared02.fact1000) (dec_true Shared02.fact979) (dec_true fact2379)

/-- Existence of the indicated topological profile. -/
theorem existsRow1388 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940058111 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LexicographicHilbertCube), inferInstance, realises1388⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard08
