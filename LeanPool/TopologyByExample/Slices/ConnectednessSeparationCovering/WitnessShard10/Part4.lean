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
import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
public import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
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
import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples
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
import LeanPool.TopologyByExample.Theorems.TangentDiscArcs
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.UpperPlaneMetacompactExamples
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard10.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness583 : (¬(T0Space ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailIndiscretePair)
    ⊕ (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailIndiscretePair)
    ⊕ (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)))) := ⟨fact1362, fact1364, fact1366, fact1368,
    fact1374, fact1376, fact1378, fact1381, fact1382, fact1385, fact1387, fact1388, fact1389,
    fact1392, fact1393, fact1396, fact1397, fact1398, fact1399, fact1401, fact1403, fact1405,
    fact1407, fact1409, fact1412, fact1413, fact1415, fact1419, fact1421, fact1423⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises583 : Core.studyRow ((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)) = (fun i ↦ (134242688 : Nat).testBit i.val) :=
  Core.mk_realises 134242688 (dec_false fact1362) (dec_false fact1364) (dec_false fact1366)
    (dec_false fact1368) (dec_false fact1374) (dec_false fact1376) (dec_false fact1378) (dec_true
    fact1381) (dec_true fact1382) (dec_false fact1385) (dec_false fact1387) (dec_false fact1388)
    (dec_false fact1389) (dec_true fact1392) (dec_true fact1393) (dec_false fact1396) (dec_false
    fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false fact1401) (dec_false fact1403)
    (dec_false fact1405) (dec_false fact1407) (dec_false fact1409) (dec_false fact1412) (dec_false
    fact1413) (dec_false fact1415) (dec_true fact1419) (dec_false fact1421) (dec_false fact1423)

/-- Existence of the indicated topological profile. -/
theorem existsRow583 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242688 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailIndiscretePair) ⊕
    (TopologyByExample.OmegaOneTailIndiscretePair)), inferInstance, realises583⟩
-- 100000011000011000000000000100: sum( omega-one-tail-circle-plus-point,
--   omega-one-tail-circle-plus-point)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness584 : (T0Space ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailCirclePlusPoint)
    ⊕ (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)))) := ⟨fact1425, fact1431, fact1435, fact1437,
    fact1442, fact1446, fact1448, fact1451, fact1452, fact1454, fact1455, fact1456, fact1457,
    fact1460, fact1461, fact1463, fact1464, fact1465, fact1466, fact1470, fact1472, fact1474,
    fact1478, fact1479, fact1480, fact1482, fact1484, fact1487, fact1488, fact1489⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises584 : Core.studyRow ((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)) = (fun i ↦ (134242689 : Nat).testBit i.val) :=
  Core.mk_realises 134242689 (dec_true fact1425) (dec_false fact1431) (dec_false fact1435)
    (dec_false fact1437) (dec_false fact1442) (dec_false fact1446) (dec_false fact1448) (dec_true
    fact1451) (dec_true fact1452) (dec_false fact1454) (dec_false fact1455) (dec_false fact1456)
    (dec_false fact1457) (dec_true fact1460) (dec_true fact1461) (dec_false fact1463) (dec_false
    fact1464) (dec_false fact1465) (dec_false fact1466) (dec_false fact1470) (dec_false fact1472)
    (dec_false fact1474) (dec_false fact1478) (dec_false fact1479) (dec_false fact1480) (dec_false
    fact1482) (dec_false fact1484) (dec_true fact1487) (dec_false fact1488) (dec_false fact1489)

/-- Existence of the indicated topological profile. -/
theorem existsRow584 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242689 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailCirclePlusPoint) ⊕
    (TopologyByExample.OmegaOneTailCirclePlusPoint)), inferInstance, realises584⟩
-- 000001100011011000000000000100: indiscrete-tail-blowup(niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness591 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))
    ∧ (¬(NormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))
    ∧ (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)))) := ⟨fact1490, fact1491, fact1494, fact1495, fact1496,
    fact1497, fact1498, fact1499, fact1500, fact1501, fact1502, fact1492, fact1493, fact1503,
    fact1504, fact1505, fact1506, fact1507, fact1508, fact1509, fact1510, fact1511, fact1512,
    fact1513, fact1515, fact1516, fact1517, fact1518, fact1519, fact1520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises591 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.Niemytzki)) = (fun i ↦ (134245472 : Nat).testBit i.val) :=
  Core.mk_realises 134245472 (dec_false fact1490) (dec_false fact1491) (dec_false fact1494)
    (dec_false fact1495) (dec_false fact1496) (dec_true fact1497) (dec_true fact1498) (dec_false
    fact1499) (dec_false fact1500) (dec_false fact1501) (dec_true fact1502) (dec_true fact1492)
    (dec_false fact1493) (dec_true fact1503) (dec_true fact1504) (dec_false fact1505) (dec_false
    fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false fact1509) (dec_false fact1510)
    (dec_false fact1511) (dec_false fact1512) (dec_false fact1513) (dec_false fact1515) (dec_false
    fact1516) (dec_false fact1517) (dec_true fact1518) (dec_false fact1519) (dec_false fact1520)

/-- Existence of the indicated topological profile. -/
theorem existsRow591 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245472 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.Niemytzki)), inferInstance,
    realises591⟩
-- 000000010011011000000000000100: indiscrete-tail-blowup(uniform-cone(omega-one-tail-half-disc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness592 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) := ⟨fact1522, fact1523, fact1527, fact1528,
    fact1529, fact1536, fact1540, fact1545, fact1548, fact1551, fact1553, fact1525, fact1526,
    fact1558, fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567,
    fact1568, fact1569, fact1572, fact1573, fact1574, fact1577, fact1579, fact1582⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises592 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))) = (fun i ↦ (134245504
    : Nat).testBit i.val) :=
  Core.mk_realises 134245504 (dec_false fact1522) (dec_false fact1523) (dec_false fact1527)
    (dec_false fact1528) (dec_false fact1529) (dec_false fact1536) (dec_false fact1540) (dec_true
    fact1545) (dec_false fact1548) (dec_false fact1551) (dec_true fact1553) (dec_true fact1525)
    (dec_false fact1526) (dec_true fact1558) (dec_true fact1560) (dec_false fact1561) (dec_false
    fact1562) (dec_false fact1563) (dec_false fact1564) (dec_false fact1565) (dec_false fact1566)
    (dec_false fact1567) (dec_false fact1568) (dec_false fact1569) (dec_false fact1572) (dec_false
    fact1573) (dec_false fact1574) (dec_true fact1577) (dec_false fact1579) (dec_false fact1582)

/-- Existence of the indicated topological profile. -/
theorem existsRow592 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245504 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))), inferInstance, realises592⟩
-- 000001100011111000000000000100: indiscrete-loop-blowup(niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness603 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))
    ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))
    ∧ (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)))) := ⟨fact925, fact927, fact931, fact933, fact935, fact937,
    fact939, fact941, fact943, fact945, fact1583, fact1584, fact1586, fact952, fact929, fact930,
    fact1587, fact1588, fact1589, fact959, fact961, fact963, fact965, fact967, fact970, fact972,
    fact974, fact976, fact979, fact981⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises603 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.Niemytzki)) = (fun i ↦ (134249568 : Nat).testBit i.val) :=
  Core.mk_realises 134249568 (dec_false fact925) (dec_false fact927) (dec_false fact931) (dec_false
    fact933) (dec_false fact935) (dec_true fact937) (dec_true fact939) (dec_false fact941)
    (dec_false fact943) (dec_false fact945) (dec_true fact1583) (dec_true fact1584) (dec_true
    fact1586) (dec_true fact952) (dec_true fact929) (dec_false fact930) (dec_false fact1587)
    (dec_false fact1588) (dec_false fact1589) (dec_false fact959) (dec_false fact961) (dec_false
    fact963) (dec_false fact965) (dec_false fact967) (dec_false fact970) (dec_false fact972)
    (dec_false fact974) (dec_true fact976) (dec_false fact979) (dec_false fact981)

/-- Existence of the indicated topological profile. -/
theorem existsRow603 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249568 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.Niemytzki)), inferInstance,
    realises603⟩
-- 000000010011111000000000000100: indiscrete-loop-blowup(uniform-cone(omega-one-tail-half-disc))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness604 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))))) := ⟨fact1590, fact1591, fact1594, fact1595,
    fact1596, fact1597, fact1598, fact1599, fact1600, fact1601, fact1602, fact1603, fact1605,
    fact1606, fact1592, fact1593, fact1607, fact1608, fact1609, fact1610, fact1611, fact1612,
    fact1613, fact1614, fact1616, fact1617, fact1618, fact1619, fact1620, fact1621⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises604 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))) = (fun i ↦ (134249600
    : Nat).testBit i.val) :=
  Core.mk_realises 134249600 (dec_false fact1590) (dec_false fact1591) (dec_false fact1594)
    (dec_false fact1595) (dec_false fact1596) (dec_false fact1597) (dec_false fact1598) (dec_true
    fact1599) (dec_false fact1600) (dec_false fact1601) (dec_true fact1602) (dec_true fact1603)
    (dec_true fact1605) (dec_true fact1606) (dec_true fact1592) (dec_false fact1593) (dec_false
    fact1607) (dec_false fact1608) (dec_false fact1609) (dec_false fact1610) (dec_false fact1611)
    (dec_false fact1612) (dec_false fact1613) (dec_false fact1614) (dec_false fact1616) (dec_false
    fact1617) (dec_false fact1618) (dec_true fact1619) (dec_false fact1620) (dec_false fact1621)

/-- Existence of the indicated topological profile. -/
theorem existsRow604 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249600 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))), inferInstance, realises604⟩
-- 000001100000011100000000000100: sum(double-pointed-reals, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness620 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(T2Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (RegularSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.Niemytzki))) ∧ (CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki))) ∧ (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.Niemytzki)))) := ⟨fact1622, fact1623, fact1624, fact1625, fact1626,
    fact1627, fact1628, fact1629, fact1630, fact1631, fact1634, fact1635, fact1636, fact1637,
    fact1638, fact1639, fact1640, fact1642, fact1643, fact1644, fact1645, fact1646, fact1647,
    fact1648, fact1649, fact1650, fact1651, fact1652, fact1653, fact1654⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises620 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)) =
    (fun i ↦ (134275168 : Nat).testBit i.val) :=
  Core.mk_realises 134275168 (dec_false fact1622) (dec_false fact1623) (dec_false fact1624)
    (dec_false fact1625) (dec_false fact1626) (dec_true fact1627) (dec_true fact1628) (dec_false
    fact1629) (dec_false fact1630) (dec_false fact1631) (dec_false fact1634) (dec_false fact1635)
    (dec_false fact1636) (dec_true fact1637) (dec_true fact1638) (dec_true fact1639) (dec_false
    fact1640) (dec_false fact1642) (dec_false fact1643) (dec_false fact1644) (dec_false fact1645)
    (dec_false fact1646) (dec_false fact1647) (dec_false fact1648) (dec_false fact1649) (dec_false
    fact1650) (dec_false fact1651) (dec_true fact1652) (dec_false fact1653) (dec_false fact1654)

/-- Existence of the indicated topological profile. -/
theorem existsRow620 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275168 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.Niemytzki)), inferInstance, realises620⟩
-- 111111100000011100000000000100: sum(niemytzki-plane, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness621 : (T0Space ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧
    (T1Space ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧ (T2Space
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧ (T25Space
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki))) ∧ (RegularSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki))) ∧ (CompletelyRegularSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (LocallyConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)))) := ⟨fact1655, fact1656,
    fact1657, fact1658, fact1659, fact1660, fact1661, fact1662, fact1663, fact1664, fact1665,
    fact1666, fact1667, fact1668, fact1669, fact1670, fact1671, fact1673, fact1674, fact1672,
    fact1676, fact1678, fact1680, fact1682, fact1683, fact1684, fact1686, fact1687, fact1688,
    fact1689⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises621 : Core.studyRow ((TopologyByExample.Niemytzki) ⊕
    (TopologyByExample.Niemytzki)) = (fun i ↦ (134275199 : Nat).testBit i.val) :=
  Core.mk_realises 134275199 (dec_true fact1655) (dec_true fact1656) (dec_true fact1657) (dec_true
    fact1658) (dec_true fact1659) (dec_true fact1660) (dec_true fact1661) (dec_false fact1662)
    (dec_false fact1663) (dec_false fact1664) (dec_false fact1665) (dec_false fact1666) (dec_false
    fact1667) (dec_true fact1668) (dec_true fact1669) (dec_true fact1670) (dec_false fact1671)
    (dec_false fact1673) (dec_false fact1674) (dec_false fact1672) (dec_false fact1676) (dec_false
    fact1678) (dec_false fact1680) (dec_false fact1682) (dec_false fact1683) (dec_false fact1684)
    (dec_false fact1686) (dec_true fact1687) (dec_false fact1688) (dec_false fact1689)

/-- Existence of the indicated topological profile. -/
theorem existsRow621 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275199 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Niemytzki) ⊕ (TopologyByExample.Niemytzki)), inferInstance, realises621⟩
-- 000000010000011100000000000100: sum(double-pointed-reals, omega-one-tail-half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness622 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(RegularSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(CompletelyRegularSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(CompletelyNormalSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(PerfectlyNormalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (LocallyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (LocallyPathConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(DiscreteTopology ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ParacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) := ⟨fact1690, fact1691, fact1692, fact1693,
    fact1694, fact1695, fact1696, fact1697, fact1698, fact1699, fact1701, fact1702, fact1703,
    fact1704, fact1705, fact1706, fact1707, fact1709, fact1710, fact1711, fact1712, fact1713,
    fact1714, fact1715, fact1716, fact1717, fact1718, fact1719, fact1720, fact1721⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises622 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)) = (fun i ↦ (134275200 : Nat).testBit i.val) :=
  Core.mk_realises 134275200 (dec_false fact1690) (dec_false fact1691) (dec_false fact1692)
    (dec_false fact1693) (dec_false fact1694) (dec_false fact1695) (dec_false fact1696) (dec_true
    fact1697) (dec_false fact1698) (dec_false fact1699) (dec_false fact1701) (dec_false fact1702)
    (dec_false fact1703) (dec_true fact1704) (dec_true fact1705) (dec_true fact1706) (dec_false
    fact1707) (dec_false fact1709) (dec_false fact1710) (dec_false fact1711) (dec_false fact1712)
    (dec_false fact1713) (dec_false fact1714) (dec_false fact1715) (dec_false fact1716) (dec_false
    fact1717) (dec_false fact1718) (dec_true fact1719) (dec_false fact1720) (dec_false fact1721)

/-- Existence of the indicated topological profile. -/
theorem existsRow622 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275200 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)), inferInstance,
    realises622⟩
-- 100000010000011100000000000100: sum(omega-one-tail-half-disc, omega-one-tail-half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness623 : (T0Space ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)))) :=
    ⟨fact1723, fact1726, fact1728, fact1730, fact1734, fact1735, fact1736, fact1737, fact1738,
    fact1739, fact1740, fact1741, fact1742, fact1743, fact1744, fact1745, fact1746, fact1747,
    fact1748, fact1751, fact1753, fact1755, fact1757, fact1760, fact1763, fact1765, fact1767,
    fact1768, fact1769, fact1770⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises623 : Core.studyRow ((TopologyByExample.OmegaOneTailHalfDisc) ⊕
    (TopologyByExample.OmegaOneTailHalfDisc)) = (fun i ↦ (134275201 : Nat).testBit i.val) :=
  Core.mk_realises 134275201 (dec_true fact1723) (dec_false fact1726) (dec_false fact1728)
    (dec_false fact1730) (dec_false fact1734) (dec_false fact1735) (dec_false fact1736) (dec_true
    fact1737) (dec_false fact1738) (dec_false fact1739) (dec_false fact1740) (dec_false fact1741)
    (dec_false fact1742) (dec_true fact1743) (dec_true fact1744) (dec_true fact1745) (dec_false
    fact1746) (dec_false fact1747) (dec_false fact1748) (dec_false fact1751) (dec_false fact1753)
    (dec_false fact1755) (dec_false fact1757) (dec_false fact1760) (dec_false fact1763) (dec_false
    fact1765) (dec_false fact1767) (dec_true fact1768) (dec_false fact1769) (dec_false fact1770)

/-- Existence of the indicated topological profile. -/
theorem existsRow623 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275201 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailHalfDisc) ⊕ (TopologyByExample.OmegaOneTailHalfDisc)),
    inferInstance, realises623⟩
-- 000000011000011100000000000100: sum(double-pointed-reals, omega-one-tail-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness626 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(CompletelyRegularSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧ (CompletelyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧ (¬(PerfectlyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(PreconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (LocallyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧ (LocallyPathConnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TotallySeparatedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(ZeroDimensionalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧ (¬(CompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(ParacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)))) := ⟨fact1771, fact1772,
    fact1773, fact1774, fact1775, fact1781, fact1784, fact1787, fact1788, fact1790, fact1792,
    fact1793, fact1794, fact1798, fact1799, fact1800, fact1801, fact1803, fact1804, fact1805,
    fact1806, fact1807, fact1808, fact1809, fact1810, fact1811, fact1812, fact1816, fact1817,
    fact1819⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises626 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOneTailCircle)) = (fun i ↦ (134275456 : Nat).testBit i.val) :=
  Core.mk_realises 134275456 (dec_false fact1771) (dec_false fact1772) (dec_false fact1773)
    (dec_false fact1774) (dec_false fact1775) (dec_false fact1781) (dec_false fact1784) (dec_true
    fact1787) (dec_true fact1788) (dec_false fact1790) (dec_false fact1792) (dec_false fact1793)
    (dec_false fact1794) (dec_true fact1798) (dec_true fact1799) (dec_true fact1800) (dec_false
    fact1801) (dec_false fact1803) (dec_false fact1804) (dec_false fact1805) (dec_false fact1806)
    (dec_false fact1807) (dec_false fact1808) (dec_false fact1809) (dec_false fact1810) (dec_false
    fact1811) (dec_false fact1812) (dec_true fact1816) (dec_false fact1817) (dec_false fact1819)

/-- Existence of the indicated topological profile. -/
theorem existsRow626 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275456 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOneTailCircle)), inferInstance, realises626⟩
-- 100000011000011100000000000100: sum(omega-one-tail-circle, omega-one-tail-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness627 : (T0Space ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailCircle)
    ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧
    (CompletelyNormalSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)))) :=
    ⟨fact1821, fact1824, fact1826, fact1828, fact1832, fact1833, fact1834, fact1835, fact1836,
    fact1837, fact1838, fact1839, fact1840, fact1841, fact1842, fact1843, fact1844, fact1845,
    fact1846, fact1849, fact1851, fact1853, fact1855, fact1858, fact1861, fact1863, fact1865,
    fact1866, fact1867, fact1868⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises627 : Core.studyRow ((TopologyByExample.OmegaOneTailCircle) ⊕
    (TopologyByExample.OmegaOneTailCircle)) = (fun i ↦ (134275457 : Nat).testBit i.val) :=
  Core.mk_realises 134275457 (dec_true fact1821) (dec_false fact1824) (dec_false fact1826)
    (dec_false fact1828) (dec_false fact1832) (dec_false fact1833) (dec_false fact1834) (dec_true
    fact1835) (dec_true fact1836) (dec_false fact1837) (dec_false fact1838) (dec_false fact1839)
    (dec_false fact1840) (dec_true fact1841) (dec_true fact1842) (dec_true fact1843) (dec_false
    fact1844) (dec_false fact1845) (dec_false fact1846) (dec_false fact1849) (dec_false fact1851)
    (dec_false fact1853) (dec_false fact1855) (dec_false fact1858) (dec_false fact1861) (dec_false
    fact1863) (dec_false fact1865) (dec_true fact1866) (dec_false fact1867) (dec_false fact1868)

/-- Existence of the indicated topological profile. -/
theorem existsRow627 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275457 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailCircle) ⊕ (TopologyByExample.OmegaOneTailCircle)),
    inferInstance, realises627⟩
-- 000001100011111100000000000100: product(indiscrete-reals, niemytzki-plane)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness644 : (¬(T0Space ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧
    (¬(T1Space ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(T2Space ((WithTopology
    (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(T25Space ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (RegularSpace ((WithTopology (ℝ) ⊤)
    × (TopologyByExample.Niemytzki))) ∧ (CompletelyRegularSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki))) ∧ (¬(NormalSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (¬(CompletelyNormalSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (PreconnectedSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology (ℝ)
    ⊤) × (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.ArcConnectedSpace ((WithTopology (ℝ)
    ⊤) × (TopologyByExample.Niemytzki))) ∧ (LocallyConnectedSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki))) ∧ (LocallyPathConnectedSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology
    (ℝ) ⊤) × (TopologyByExample.Niemytzki))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology
    (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(DiscreteTopology ((WithTopology
    (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki))) ∧ (¬(CompactSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) ∧ (¬(ParacompactSpace ((WithTopology (ℝ) ⊤) ×
    (TopologyByExample.Niemytzki)))) := ⟨fact1869, fact1870, fact1871, fact1872, fact1873,
    fact1874, fact1875, fact1876, fact1877, fact1878, fact1879, fact1880, fact1881, fact1882,
    fact1883, fact1884, fact1886, fact1887, fact1888, fact1889, fact1890, fact1891, fact1892,
    fact1893, fact1894, fact1895, fact1896, fact1897, fact1898, fact1899⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises644 : Core.studyRow ((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)) = (fun
    i ↦ (134282336 : Nat).testBit i.val) :=
  Core.mk_realises 134282336 (dec_false fact1869) (dec_false fact1870) (dec_false fact1871)
    (dec_false fact1872) (dec_false fact1873) (dec_true fact1874) (dec_true fact1875) (dec_false
    fact1876) (dec_false fact1877) (dec_false fact1878) (dec_true fact1879) (dec_true fact1880)
    (dec_true fact1881) (dec_true fact1882) (dec_true fact1883) (dec_true fact1884) (dec_false
    fact1886) (dec_false fact1887) (dec_false fact1888) (dec_false fact1889) (dec_false fact1890)
    (dec_false fact1891) (dec_false fact1892) (dec_false fact1893) (dec_false fact1894) (dec_false
    fact1895) (dec_false fact1896) (dec_true fact1897) (dec_false fact1898) (dec_false fact1899)

/-- Existence of the indicated topological profile. -/
theorem existsRow644 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282336 : Nat).testBit i.val) :=
  ⟨((WithTopology (ℝ) ⊤) × (TopologyByExample.Niemytzki)), inferInstance, realises644⟩
-- 111111100011111100000000000100: niemytzki-plane

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness645 : (T0Space TopologyByExample.Niemytzki) ∧ (T1Space TopologyByExample.Niemytzki)
    ∧ (T2Space TopologyByExample.Niemytzki) ∧ (T25Space TopologyByExample.Niemytzki) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.Niemytzki) ∧ (RegularSpace
    TopologyByExample.Niemytzki) ∧ (CompletelyRegularSpace TopologyByExample.Niemytzki) ∧
    (¬(NormalSpace TopologyByExample.Niemytzki)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.Niemytzki)) ∧ (¬(PerfectlyNormalSpace TopologyByExample.Niemytzki)) ∧
    (PreconnectedSpace TopologyByExample.Niemytzki) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Niemytzki) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.Niemytzki) ∧ (LocallyConnectedSpace TopologyByExample.Niemytzki) ∧
    (LocallyPathConnectedSpace TopologyByExample.Niemytzki) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Niemytzki) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Niemytzki)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Niemytzki)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Niemytzki)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Niemytzki)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Niemytzki)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Niemytzki)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Niemytzki)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.Niemytzki)) ∧ (¬(DiscreteTopology
    TopologyByExample.Niemytzki)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Niemytzki)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Niemytzki)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Niemytzki) ∧ (¬(CompactSpace TopologyByExample.Niemytzki)) ∧
    (¬(ParacompactSpace TopologyByExample.Niemytzki)) := ⟨fact874, fact871, fact870, fact880,
    fact882, fact879, fact878, fact888, fact890, fact893, fact896, fact895, fact1585, fact951,
    fact904, fact903, fact1191, fact1192, fact1190, fact907, fact1675, fact1677, fact1679,
    fact1681, fact906, fact917, fact1685, fact920, fact978, fact923⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises645 : Core.studyRow (TopologyByExample.Niemytzki) = (fun i ↦ (134282367 :
    Nat).testBit i.val) :=
  Core.mk_realises 134282367 (dec_true fact874) (dec_true fact871) (dec_true fact870) (dec_true
    fact880) (dec_true fact882) (dec_true fact879) (dec_true fact878) (dec_false fact888)
    (dec_false fact890) (dec_false fact893) (dec_true fact896) (dec_true fact895) (dec_true
    fact1585) (dec_true fact951) (dec_true fact904) (dec_true fact903) (dec_false fact1191)
    (dec_false fact1192) (dec_false fact1190) (dec_false fact907) (dec_false fact1675) (dec_false
    fact1677) (dec_false fact1679) (dec_false fact1681) (dec_false fact906) (dec_false fact917)
    (dec_false fact1685) (dec_true fact920) (dec_false fact978) (dec_false fact923)

/-- Existence of the indicated topological profile. -/
theorem existsRow645 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282367 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Niemytzki), inferInstance, realises645⟩
-- 100000010011111100000000000100: uniform-cone(omega-one-tail-half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness647 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)))) := ⟨fact1900,
    fact1901, fact1902, fact1903, fact1904, fact1535, fact1539, fact1544, fact1547, fact1550,
    fact1552, fact1524, fact1604, fact1557, fact1559, fact1905, fact1906, fact1907, fact1908,
    fact1909, fact1910, fact1911, fact1912, fact1913, fact1915, fact1914, fact1916, fact1576,
    fact1578, fact1581⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises647 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailHalfDisc)) = (fun i ↦ (134282369 : Nat).testBit i.val) :=
  Core.mk_realises 134282369 (dec_true fact1900) (dec_false fact1901) (dec_false fact1902)
    (dec_false fact1903) (dec_false fact1904) (dec_false fact1535) (dec_false fact1539) (dec_true
    fact1544) (dec_false fact1547) (dec_false fact1550) (dec_true fact1552) (dec_true fact1524)
    (dec_true fact1604) (dec_true fact1557) (dec_true fact1559) (dec_true fact1905) (dec_false
    fact1906) (dec_false fact1907) (dec_false fact1908) (dec_false fact1909) (dec_false fact1910)
    (dec_false fact1911) (dec_false fact1912) (dec_false fact1913) (dec_false fact1915) (dec_false
    fact1914) (dec_false fact1916) (dec_true fact1576) (dec_false fact1578) (dec_false fact1581)

/-- Existence of the indicated topological profile. -/
theorem existsRow647 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282369 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailHalfDisc)), inferInstance,
    realises647⟩
-- 100000010011100000100000000100: product(integer-broom, omega-one-tail-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness682 : (T0Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(T1Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T2Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T25Space ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(RegularSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (NormalSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (PreconnectedSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.OmegaOneTailComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompactSpace ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ParacompactSpace ((TopologyByExample.IntegerBroom)
    × (TopologyByExample.OmegaOneTailComb)))) := ⟨fact1917, fact1918, fact1919, fact1920, fact1921,
    fact1922, fact1923, fact1925, fact1926, fact1927, fact1929, fact1930, fact1931, fact1932,
    fact1933, fact1934, fact1935, fact1936, fact1937, fact1938, fact1939, fact1940, fact1941,
    fact1942, fact1943, fact1944, fact1945, fact1946, fact1947, fact1948⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises682 : Core.studyRow ((TopologyByExample.IntegerBroom) ×
    (TopologyByExample.OmegaOneTailComb)) = (fun i ↦ (134487169 : Nat).testBit i.val) :=
  Core.mk_realises 134487169 (dec_true fact1917) (dec_false fact1918) (dec_false fact1919)
    (dec_false fact1920) (dec_false fact1921) (dec_false fact1922) (dec_false fact1923) (dec_true
    fact1925) (dec_false fact1926) (dec_false fact1927) (dec_true fact1929) (dec_true fact1930)
    (dec_true fact1931) (dec_false fact1932) (dec_false fact1933) (dec_false fact1934) (dec_false
    fact1935) (dec_false fact1936) (dec_true fact1937) (dec_false fact1938) (dec_false fact1939)
    (dec_false fact1940) (dec_false fact1941) (dec_false fact1942) (dec_false fact1943) (dec_false
    fact1944) (dec_false fact1945) (dec_true fact1946) (dec_false fact1947) (dec_false fact1948)

/-- Existence of the indicated topological profile. -/
theorem existsRow682 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487169 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IntegerBroom) × (TopologyByExample.OmegaOneTailComb)), inferInstance,
    realises682⟩
-- 000000011011100000100000000100: product(indiscrete-pair, omega-one-tail-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness683 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T25Space ((WithTopology
    Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb))) ∧
    (TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)))) := ⟨fact1949, fact1950,
    fact1951, fact1952, fact1953, fact1954, fact1955, fact1956, fact1957, fact1958, fact1959,
    fact1960, fact1961, fact1962, fact1963, fact1964, fact1965, fact1966, fact1967, fact1968,
    fact1969, fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1976, fact1977,
    fact1978⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises683 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb))
    = (fun i ↦ (134487424 : Nat).testBit i.val) :=
  Core.mk_realises 134487424 (dec_false fact1949) (dec_false fact1950) (dec_false fact1951)
    (dec_false fact1952) (dec_false fact1953) (dec_false fact1954) (dec_false fact1955) (dec_true
    fact1956) (dec_true fact1957) (dec_false fact1958) (dec_true fact1959) (dec_true fact1960)
    (dec_true fact1961) (dec_false fact1962) (dec_false fact1963) (dec_false fact1964) (dec_false
    fact1965) (dec_false fact1966) (dec_true fact1967) (dec_false fact1968) (dec_false fact1969)
    (dec_false fact1970) (dec_false fact1971) (dec_false fact1972) (dec_false fact1973) (dec_false
    fact1974) (dec_false fact1975) (dec_true fact1976) (dec_false fact1977) (dec_false fact1978)

/-- Existence of the indicated topological profile. -/
theorem existsRow683 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487424 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailComb)), inferInstance, realises683⟩
-- 100000011011100000100000000100: omega-one-tail-comb

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness684 : (T0Space TopologyByExample.OmegaOneTailComb) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailComb)) ∧
    (¬(T25Space TopologyByExample.OmegaOneTailComb)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailComb)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailComb)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (NormalSpace TopologyByExample.OmegaOneTailComb) ∧
    (CompletelyNormalSpace TopologyByExample.OmegaOneTailComb) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (PreconnectedSpace TopologyByExample.OmegaOneTailComb) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.OmegaOneTailComb) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.OmegaOneTailComb) ∧
    (¬(LocallyConnectedSpace TopologyByExample.OmegaOneTailComb)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailComb)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailComb) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailComb)) ∧ (¬(DiscreteTopology TopologyByExample.OmegaOneTailComb))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOneTailComb)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOneTailComb)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailComb) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailComb)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailComb)) := ⟨fact771, fact777, fact779, fact781, fact786, fact790,
    fact792, fact795, fact794, fact798, fact1928, fact812, fact821, fact803, fact805, fact807,
    fact784, fact1979, fact783, fact813, fact815, fact817, fact819, fact822, fact824, fact828,
    fact830, fact833, fact774, fact827⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises684 : Core.studyRow (TopologyByExample.OmegaOneTailComb) = (fun i ↦ (134487425 :
    Nat).testBit i.val) :=
  Core.mk_realises 134487425 (dec_true fact771) (dec_false fact777) (dec_false fact779) (dec_false
    fact781) (dec_false fact786) (dec_false fact790) (dec_false fact792) (dec_true fact795)
    (dec_true fact794) (dec_false fact798) (dec_true fact1928) (dec_true fact812) (dec_true
    fact821) (dec_false fact803) (dec_false fact805) (dec_false fact807) (dec_false fact784)
    (dec_false fact1979) (dec_true fact783) (dec_false fact813) (dec_false fact815) (dec_false
    fact817) (dec_false fact819) (dec_false fact822) (dec_false fact824) (dec_false fact828)
    (dec_false fact830) (dec_true fact833) (dec_false fact774) (dec_false fact827)

/-- Existence of the indicated topological profile. -/
theorem existsRow684 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487425 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailComb), inferInstance, realises684⟩
-- 100000010011010000100000000100: omega-one-tail-kirch

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness697 : (T0Space TopologyByExample.OmegaOneTailKirch) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailKirch)) ∧
    (¬(T25Space TopologyByExample.OmegaOneTailKirch)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailKirch)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailKirch)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (NormalSpace TopologyByExample.OmegaOneTailKirch) ∧
    (¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailKirch)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (PreconnectedSpace TopologyByExample.OmegaOneTailKirch)
    ∧ (TopologyByExample.PathPreconnectedSpace TopologyByExample.OmegaOneTailKirch) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.OmegaOneTailKirch)) ∧
    (LocallyConnectedSpace TopologyByExample.OmegaOneTailKirch) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailKirch)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailKirch) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailKirch)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailKirch) ∧ (¬(CompactSpace TopologyByExample.OmegaOneTailKirch)) ∧
    (¬(ParacompactSpace TopologyByExample.OmegaOneTailKirch)) := ⟨fact189, fact195, fact199,
    fact201, fact206, fact210, fact212, fact214, fact216, fact218, fact1980, fact197, fact198,
    fact224, fact226, fact228, fact204, fact1981, fact203, fact233, fact237, fact239, fact241,
    fact235, fact236, fact245, fact247, fact1041, fact192, fact252⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises697 : Core.studyRow (TopologyByExample.OmegaOneTailKirch) = (fun i ↦ (134491265 :
    Nat).testBit i.val) :=
  Core.mk_realises 134491265 (dec_true fact189) (dec_false fact195) (dec_false fact199) (dec_false
    fact201) (dec_false fact206) (dec_false fact210) (dec_false fact212) (dec_true fact214)
    (dec_false fact216) (dec_false fact218) (dec_true fact1980) (dec_true fact197) (dec_false
    fact198) (dec_true fact224) (dec_false fact226) (dec_false fact228) (dec_false fact204)
    (dec_false fact1981) (dec_true fact203) (dec_false fact233) (dec_false fact237) (dec_false
    fact239) (dec_false fact241) (dec_false fact235) (dec_false fact236) (dec_false fact245)
    (dec_false fact247) (dec_true fact1041) (dec_false fact192) (dec_false fact252)

/-- Existence of the indicated topological profile. -/
theorem existsRow697 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491265 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailKirch), inferInstance, realises697⟩
-- 000000011011010000100000000100: omega-one-tail-bernstein-indiscrete

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness698 : (¬(T0Space TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete)
    ∧ (¬(CompactSpace TopologyByExample.OmegaOneTailBernsteinIndiscrete)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailBernsteinIndiscrete)) := ⟨fact1045, fact1047, fact1049, fact1051,
    fact1057, fact1059, fact1061, fact1064, fact1063, fact1068, fact1983, fact1982, fact1984,
    fact1074, fact1076, fact1078, fact1055, fact1985, fact1054, fact1083, fact1085, fact1087,
    fact1089, fact1091, fact1094, fact1093, fact1097, fact1101, fact1103, fact1105⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises698 : Core.studyRow (TopologyByExample.OmegaOneTailBernsteinIndiscrete) = (fun i ↦
    (134491520 : Nat).testBit i.val) :=
  Core.mk_realises 134491520 (dec_false fact1045) (dec_false fact1047) (dec_false fact1049)
    (dec_false fact1051) (dec_false fact1057) (dec_false fact1059) (dec_false fact1061) (dec_true
    fact1064) (dec_true fact1063) (dec_false fact1068) (dec_true fact1983) (dec_true fact1982)
    (dec_false fact1984) (dec_true fact1074) (dec_false fact1076) (dec_false fact1078) (dec_false
    fact1055) (dec_false fact1985) (dec_true fact1054) (dec_false fact1083) (dec_false fact1085)
    (dec_false fact1087) (dec_false fact1089) (dec_false fact1091) (dec_false fact1094) (dec_false
    fact1093) (dec_false fact1097) (dec_true fact1101) (dec_false fact1103) (dec_false fact1105)

/-- Existence of the indicated topological profile. -/
theorem existsRow698 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491520 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailBernsteinIndiscrete), inferInstance, realises698⟩
-- 100000011011010000100000000100: omega-one-tail-bernstein

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness699 : (T0Space TopologyByExample.OmegaOneTailBernstein) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailBernstein)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailBernstein) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailBernstein)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailBernstein)) := ⟨fact1107, fact1113, fact1117, fact1119, fact1124,
    fact1128, fact1130, fact1133, fact1132, fact1136, fact1986, fact1115, fact1116, fact1141,
    fact1143, fact1145, fact1122, fact1987, fact1121, fact1150, fact1154, fact1156, fact1158,
    fact1152, fact1153, fact1164, fact1166, fact1169, fact1110, fact1163⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises699 : Core.studyRow (TopologyByExample.OmegaOneTailBernstein) = (fun i ↦
    (134491521 : Nat).testBit i.val) :=
  Core.mk_realises 134491521 (dec_true fact1107) (dec_false fact1113) (dec_false fact1117)
    (dec_false fact1119) (dec_false fact1124) (dec_false fact1128) (dec_false fact1130) (dec_true
    fact1133) (dec_true fact1132) (dec_false fact1136) (dec_true fact1986) (dec_true fact1115)
    (dec_false fact1116) (dec_true fact1141) (dec_false fact1143) (dec_false fact1145) (dec_false
    fact1122) (dec_false fact1987) (dec_true fact1121) (dec_false fact1150) (dec_false fact1154)
    (dec_false fact1156) (dec_false fact1158) (dec_false fact1152) (dec_false fact1153) (dec_false
    fact1164) (dec_false fact1166) (dec_true fact1169) (dec_false fact1110) (dec_false fact1163)

/-- Existence of the indicated topological profile. -/
theorem existsRow699 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134491521 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailBernstein), inferInstance, realises699⟩
-- 100000000011110000100000000100: product(omega-one-tail-kirch, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness701 : (T0Space ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailKirch)
    × (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (PreconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)))) :=
    ⟨fact1988, fact1990, fact1991, fact1992, fact1993, fact1994, fact1995, fact1996, fact1997,
    fact1998, fact1999, fact2000, fact2001, fact2002, fact2003, fact2004, fact2005, fact2006,
    fact2007, fact2008, fact2009, fact2010, fact2011, fact2012, fact2013, fact2014, fact2015,
    fact2016, fact2017, fact2018⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises701 : Core.studyRow ((TopologyByExample.OmegaOneTailKirch) ×
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (134495233 : Nat).testBit i.val) :=
  Core.mk_realises 134495233 (dec_true fact1988) (dec_false fact1990) (dec_false fact1991)
    (dec_false fact1992) (dec_false fact1993) (dec_false fact1994) (dec_false fact1995) (dec_false
    fact1996) (dec_false fact1997) (dec_false fact1998) (dec_true fact1999) (dec_true fact2000)
    (dec_true fact2001) (dec_true fact2002) (dec_false fact2003) (dec_false fact2004) (dec_false
    fact2005) (dec_false fact2006) (dec_true fact2007) (dec_false fact2008) (dec_false fact2009)
    (dec_false fact2010) (dec_false fact2011) (dec_false fact2012) (dec_false fact2013) (dec_false
    fact2014) (dec_false fact2015) (dec_true fact2016) (dec_false fact2017) (dec_false fact2018)

/-- Existence of the indicated topological profile. -/
theorem existsRow701 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495233 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKirch) × (TopologyByExample.OverlappingInterval)),
    inferInstance, realises701⟩
-- 000000010011110000100000000100: product(omega-one-tail-kirch, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness707 : (¬(T0Space ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ)
    ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology
    (ℝ) ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailKirch) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailKirch)
    × (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)))) := ⟨fact2019, fact2020,
    fact2021, fact2022, fact2023, fact2024, fact2025, fact2026, fact2027, fact2028, fact2029,
    fact2030, fact2031, fact2032, fact2033, fact2034, fact2035, fact2036, fact2037, fact2038,
    fact2039, fact2040, fact2041, fact2042, fact2043, fact2044, fact2045, fact2046, fact2047,
    fact2048⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises707 : Core.studyRow ((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤))
    = (fun i ↦ (134495360 : Nat).testBit i.val) :=
  Core.mk_realises 134495360 (dec_false fact2019) (dec_false fact2020) (dec_false fact2021)
    (dec_false fact2022) (dec_false fact2023) (dec_false fact2024) (dec_false fact2025) (dec_true
    fact2026) (dec_false fact2027) (dec_false fact2028) (dec_true fact2029) (dec_true fact2030)
    (dec_true fact2031) (dec_true fact2032) (dec_false fact2033) (dec_false fact2034) (dec_false
    fact2035) (dec_false fact2036) (dec_true fact2037) (dec_false fact2038) (dec_false fact2039)
    (dec_false fact2040) (dec_false fact2041) (dec_false fact2042) (dec_false fact2043) (dec_false
    fact2044) (dec_false fact2045) (dec_true fact2046) (dec_false fact2047) (dec_false fact2048)

/-- Existence of the indicated topological profile. -/
theorem existsRow707 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495360 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKirch) × (WithTopology (ℝ) ⊤)), inferInstance, realises707⟩
-- 000000011011110000100000000100: product(omega-one-tail-bernstein, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness709 : (¬(T0Space ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailBernstein)
    × (WithTopology (ℝ) ⊤)))) ∧ (NormalSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology
    (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology
    (ℝ) ⊤))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailBernstein) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)))) := ⟨fact2049, fact2050,
    fact2051, fact2052, fact2053, fact2054, fact2055, fact2056, fact2057, fact2058, fact2059,
    fact2060, fact2061, fact2062, fact2063, fact2064, fact2065, fact2066, fact2067, fact2068,
    fact2069, fact2070, fact2071, fact2072, fact2073, fact2074, fact2075, fact2076, fact2077,
    fact2078⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises709 : Core.studyRow ((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ)
    ⊤)) = (fun i ↦ (134495616 : Nat).testBit i.val) :=
  Core.mk_realises 134495616 (dec_false fact2049) (dec_false fact2050) (dec_false fact2051)
    (dec_false fact2052) (dec_false fact2053) (dec_false fact2054) (dec_false fact2055) (dec_true
    fact2056) (dec_true fact2057) (dec_false fact2058) (dec_true fact2059) (dec_true fact2060)
    (dec_true fact2061) (dec_true fact2062) (dec_false fact2063) (dec_false fact2064) (dec_false
    fact2065) (dec_false fact2066) (dec_true fact2067) (dec_false fact2068) (dec_false fact2069)
    (dec_false fact2070) (dec_false fact2071) (dec_false fact2072) (dec_false fact2073) (dec_false
    fact2074) (dec_false fact2075) (dec_true fact2076) (dec_false fact2077) (dec_false fact2078)

/-- Existence of the indicated topological profile. -/
theorem existsRow709 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495616 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailBernstein) × (WithTopology (ℝ) ⊤)), inferInstance, realises709⟩
-- 000000010011011000100000000100: closed-extension(omega-one-tail-kirch-indiscrete)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness715 : (¬(T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) := ⟨fact2079, fact2081, fact2082, fact2083,
    fact2084, fact2085, fact2086, fact2088, fact2092, fact2093, fact2095, fact2094, fact2096,
    fact2098, fact2097, fact2099, fact2100, fact2101, fact2102, fact2103, fact2104, fact2105,
    fact2106, fact2107, fact2108, fact2109, fact2110, fact2113, fact2114, fact2115⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises715 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)) = (fun i ↦ (134507648 : Nat).testBit i.val) :=
  Core.mk_realises 134507648 (dec_false fact2079) (dec_false fact2081) (dec_false fact2082)
    (dec_false fact2083) (dec_false fact2084) (dec_false fact2085) (dec_false fact2086) (dec_true
    fact2088) (dec_false fact2092) (dec_false fact2093) (dec_true fact2095) (dec_true fact2094)
    (dec_false fact2096) (dec_true fact2098) (dec_true fact2097) (dec_false fact2099) (dec_false
    fact2100) (dec_false fact2101) (dec_true fact2102) (dec_false fact2103) (dec_false fact2104)
    (dec_false fact2105) (dec_false fact2106) (dec_false fact2107) (dec_false fact2108) (dec_false
    fact2109) (dec_false fact2110) (dec_true fact2113) (dec_false fact2114) (dec_false fact2115)

/-- Existence of the indicated topological profile. -/
theorem existsRow715 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507648 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)),
    inferInstance, realises715⟩
-- 100000010011011000100000000100: closed-extension(omega-one-tail-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness716 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb))) ∧ (¬(CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)))) := ⟨fact2116,
    fact2117, fact2118, fact2119, fact2120, fact2121, fact2122, fact2124, fact2128, fact2129,
    fact2131, fact2130, fact2132, fact2134, fact2133, fact2135, fact2136, fact2137, fact2138,
    fact2139, fact2140, fact2141, fact2142, fact2143, fact2144, fact2145, fact2146, fact2149,
    fact2150, fact2151⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises716 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailComb)) = (fun i ↦ (134507649 : Nat).testBit i.val) :=
  Core.mk_realises 134507649 (dec_true fact2116) (dec_false fact2117) (dec_false fact2118)
    (dec_false fact2119) (dec_false fact2120) (dec_false fact2121) (dec_false fact2122) (dec_true
    fact2124) (dec_false fact2128) (dec_false fact2129) (dec_true fact2131) (dec_true fact2130)
    (dec_false fact2132) (dec_true fact2134) (dec_true fact2133) (dec_false fact2135) (dec_false
    fact2136) (dec_false fact2137) (dec_true fact2138) (dec_false fact2139) (dec_false fact2140)
    (dec_false fact2141) (dec_false fact2142) (dec_false fact2143) (dec_false fact2144) (dec_false
    fact2145) (dec_false fact2146) (dec_true fact2149) (dec_false fact2150) (dec_false fact2151)

/-- Existence of the indicated topological profile. -/
theorem existsRow716 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507649 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailComb)), inferInstance,
    realises716⟩
-- 000000011011011000100000000100: omega-one-tail-indiscrete-pair

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness717 : (¬(T0Space TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailIndiscretePair))
    ∧ (¬(RegularSpace TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOneTailIndiscretePair))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailIndiscretePair) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailIndiscretePair)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailIndiscretePair)) := ⟨fact1361, fact1363, fact1365, fact1367,
    fact1373, fact1375, fact1377, fact1380, fact1379, fact1384, fact2153, fact2152, fact1394,
    fact1391, fact1390, fact1395, fact1371, fact2154, fact1370, fact1400, fact1402, fact1404,
    fact1406, fact1408, fact1411, fact1410, fact1414, fact1418, fact1420, fact1422⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises717 : Core.studyRow (TopologyByExample.OmegaOneTailIndiscretePair) = (fun i ↦
    (134507904 : Nat).testBit i.val) :=
  Core.mk_realises 134507904 (dec_false fact1361) (dec_false fact1363) (dec_false fact1365)
    (dec_false fact1367) (dec_false fact1373) (dec_false fact1375) (dec_false fact1377) (dec_true
    fact1380) (dec_true fact1379) (dec_false fact1384) (dec_true fact2153) (dec_true fact2152)
    (dec_false fact1394) (dec_true fact1391) (dec_true fact1390) (dec_false fact1395) (dec_false
    fact1371) (dec_false fact2154) (dec_true fact1370) (dec_false fact1400) (dec_false fact1402)
    (dec_false fact1404) (dec_false fact1406) (dec_false fact1408) (dec_false fact1411) (dec_false
    fact1410) (dec_false fact1414) (dec_true fact1418) (dec_false fact1420) (dec_false fact1422)

/-- Existence of the indicated topological profile. -/
theorem existsRow717 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507904 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailIndiscretePair), inferInstance, realises717⟩
-- 100000011011011000100000000100: omega-one-tail-circle-plus-point

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness718 : (T0Space TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailCirclePlusPoint))
    ∧ (¬(RegularSpace TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOneTailCirclePlusPoint))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailCirclePlusPoint) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailCirclePlusPoint)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailCirclePlusPoint)) := ⟨fact1424, fact1430, fact1434, fact1436,
    fact1441, fact1445, fact1447, fact1450, fact1449, fact1453, fact2155, fact1432, fact1433,
    fact1459, fact1458, fact1462, fact1439, fact2156, fact1438, fact1469, fact1471, fact1473,
    fact1477, fact1467, fact1468, fact1481, fact1483, fact1486, fact1427, fact1476⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises718 : Core.studyRow (TopologyByExample.OmegaOneTailCirclePlusPoint) = (fun i ↦
    (134507905 : Nat).testBit i.val) :=
  Core.mk_realises 134507905 (dec_true fact1424) (dec_false fact1430) (dec_false fact1434)
    (dec_false fact1436) (dec_false fact1441) (dec_false fact1445) (dec_false fact1447) (dec_true
    fact1450) (dec_true fact1449) (dec_false fact1453) (dec_true fact2155) (dec_true fact1432)
    (dec_false fact1433) (dec_true fact1459) (dec_true fact1458) (dec_false fact1462) (dec_false
    fact1439) (dec_false fact2156) (dec_true fact1438) (dec_false fact1469) (dec_false fact1471)
    (dec_false fact1473) (dec_false fact1477) (dec_false fact1467) (dec_false fact1468) (dec_false
    fact1481) (dec_false fact1483) (dec_true fact1486) (dec_false fact1427) (dec_false fact1476)

/-- Existence of the indicated topological profile. -/
theorem existsRow718 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507905 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailCirclePlusPoint), inferInstance, realises718⟩
-- 000000010011111000100000000100: omega-one-tail-hewitt-star-indiscrete-loop

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness723 : (¬(T0Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (¬(T1Space TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧
    (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop))
    ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop)) := ⟨fact1300, fact1302, fact1306,
    fact1308, fact1314, fact1316, fact1318, fact1320, fact1322, fact1324, fact2158, fact2157,
    fact2159, fact1330, fact1304, fact1305, fact1312, fact2160, fact1311, fact1337, fact1339,
    fact1341, fact1343, fact1345, fact1347, fact1349, fact1351, fact1355, fact1357, fact1359⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises723 : Core.studyRow (TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop) =
    (fun i ↦ (134511744 : Nat).testBit i.val) :=
  Core.mk_realises 134511744 (dec_false fact1300) (dec_false fact1302) (dec_false fact1306)
    (dec_false fact1308) (dec_false fact1314) (dec_false fact1316) (dec_false fact1318) (dec_true
    fact1320) (dec_false fact1322) (dec_false fact1324) (dec_true fact2158) (dec_true fact2157)
    (dec_true fact2159) (dec_true fact1330) (dec_true fact1304) (dec_false fact1305) (dec_false
    fact1312) (dec_false fact2160) (dec_true fact1311) (dec_false fact1337) (dec_false fact1339)
    (dec_false fact1341) (dec_false fact1343) (dec_false fact1345) (dec_false fact1347) (dec_false
    fact1349) (dec_false fact1351) (dec_true fact1355) (dec_false fact1357) (dec_false fact1359)

/-- Existence of the indicated topological profile. -/
theorem existsRow723 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134511744 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailHewittStarIndiscreteLoop), inferInstance, realises723⟩
-- 000000011011111000100000000100: omega-one-tail-indiscrete-loop-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness725 : (¬(T0Space TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailIndiscreteLoopCircle)) := ⟨fact2161, fact2162, fact2165,
    fact2166, fact2171, fact2172, fact2173, fact2175, fact2174, fact2177, fact2179, fact2178,
    fact2180, fact2181, fact2163, fact2164, fact2169, fact2182, fact2168, fact2183, fact2184,
    fact2185, fact2186, fact2187, fact2188, fact2189, fact2190, fact2193, fact2194, fact2195⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises725 : Core.studyRow (TopologyByExample.OmegaOneTailIndiscreteLoopCircle) = (fun i
    ↦ (134512000 : Nat).testBit i.val) :=
  Core.mk_realises 134512000 (dec_false fact2161) (dec_false fact2162) (dec_false fact2165)
    (dec_false fact2166) (dec_false fact2171) (dec_false fact2172) (dec_false fact2173) (dec_true
    fact2175) (dec_true fact2174) (dec_false fact2177) (dec_true fact2179) (dec_true fact2178)
    (dec_true fact2180) (dec_true fact2181) (dec_true fact2163) (dec_false fact2164) (dec_false
    fact2169) (dec_false fact2182) (dec_true fact2168) (dec_false fact2183) (dec_false fact2184)
    (dec_false fact2185) (dec_false fact2186) (dec_false fact2187) (dec_false fact2188) (dec_false
    fact2189) (dec_false fact2190) (dec_true fact2193) (dec_false fact2194) (dec_false fact2195)

/-- Existence of the indicated topological profile. -/
theorem existsRow725 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134512000 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailIndiscreteLoopCircle), inferInstance, realises725⟩
-- 100000000011111100100000000100: product(omega-one-tail-circle, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness731 : (T0Space ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailCircle)
    × (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(NormalSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)))) := ⟨fact2196, fact2197, fact2198, fact2199,
    fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2207, fact2208, fact2209,
    fact2210, fact2211, fact2212, fact2213, fact2214, fact2215, fact2216, fact2217, fact2218,
    fact2219, fact2220, fact2221, fact2222, fact2223, fact2224, fact2225, fact2226⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises731 : Core.studyRow ((TopologyByExample.OmegaOneTailCircle) ×
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (134544385 : Nat).testBit i.val) :=
  Core.mk_realises 134544385 (dec_true fact2196) (dec_false fact2197) (dec_false fact2198)
    (dec_false fact2199) (dec_false fact2200) (dec_false fact2201) (dec_false fact2202) (dec_false
    fact2203) (dec_false fact2204) (dec_false fact2205) (dec_true fact2207) (dec_true fact2208)
    (dec_true fact2209) (dec_true fact2210) (dec_true fact2211) (dec_true fact2212) (dec_false
    fact2213) (dec_false fact2214) (dec_true fact2215) (dec_false fact2216) (dec_false fact2217)
    (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false fact2221) (dec_false
    fact2222) (dec_false fact2223) (dec_true fact2224) (dec_false fact2225) (dec_false fact2226)

/-- Existence of the indicated topological profile. -/
theorem existsRow731 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544385 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailCircle) × (TopologyByExample.OverlappingInterval)),
    inferInstance, realises731⟩
-- 000000010011111100100000000100: product(indiscrete-pair, omega-one-tail-half-disc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness737 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(RegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))))
    ∧ (NormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (PreconnectedSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))
    ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)))) := ⟨fact2227, fact2228, fact2229, fact2230,
    fact2231, fact2232, fact2233, fact2234, fact2235, fact2236, fact2238, fact2239, fact2240,
    fact2241, fact2242, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250,
    fact2251, fact2252, fact2253, fact2254, fact2255, fact2256, fact2257, fact2258⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises737 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.OmegaOneTailHalfDisc)) = (fun i ↦ (134544512 : Nat).testBit i.val) :=
  Core.mk_realises 134544512 (dec_false fact2227) (dec_false fact2228) (dec_false fact2229)
    (dec_false fact2230) (dec_false fact2231) (dec_false fact2232) (dec_false fact2233) (dec_true
    fact2234) (dec_false fact2235) (dec_false fact2236) (dec_true fact2238) (dec_true fact2239)
    (dec_true fact2240) (dec_true fact2241) (dec_true fact2242) (dec_true fact2244) (dec_false
    fact2245) (dec_false fact2246) (dec_true fact2247) (dec_false fact2248) (dec_false fact2249)
    (dec_false fact2250) (dec_false fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false
    fact2254) (dec_false fact2255) (dec_true fact2256) (dec_false fact2257) (dec_false fact2258)

/-- Existence of the indicated topological profile. -/
theorem existsRow737 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544512 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.OmegaOneTailHalfDisc)), inferInstance, realises737⟩
-- 100000010011111100100000000100: omega-one-tail-half-disc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness738 : (T0Space TopologyByExample.OmegaOneTailHalfDisc) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailHalfDisc))
    ∧ (¬(T25Space TopologyByExample.OmegaOneTailHalfDisc)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailHalfDisc)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (NormalSpace TopologyByExample.OmegaOneTailHalfDisc)
    ∧ (¬(CompletelyNormalSpace TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailHalfDisc) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailHalfDisc)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailHalfDisc)) := ⟨fact1722, fact1725, fact1727, fact1729, fact1733,
    fact1534, fact1538, fact1541, fact1546, fact1549, fact2237, fact1749, fact1758, fact1556,
    fact1555, fact1554, fact1731, fact2259, fact1537, fact1750, fact1752, fact1754, fact1756,
    fact1759, fact1762, fact1764, fact1766, fact1575, fact1531, fact1580⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises738 : Core.studyRow (TopologyByExample.OmegaOneTailHalfDisc) = (fun i ↦ (134544513
    : Nat).testBit i.val) :=
  Core.mk_realises 134544513 (dec_true fact1722) (dec_false fact1725) (dec_false fact1727)
    (dec_false fact1729) (dec_false fact1733) (dec_false fact1534) (dec_false fact1538) (dec_true
    fact1541) (dec_false fact1546) (dec_false fact1549) (dec_true fact2237) (dec_true fact1749)
    (dec_true fact1758) (dec_true fact1556) (dec_true fact1555) (dec_true fact1554) (dec_false
    fact1731) (dec_false fact2259) (dec_true fact1537) (dec_false fact1750) (dec_false fact1752)
    (dec_false fact1754) (dec_false fact1756) (dec_false fact1759) (dec_false fact1762) (dec_false
    fact1764) (dec_false fact1766) (dec_true fact1575) (dec_false fact1531) (dec_false fact1580)

/-- Existence of the indicated topological profile. -/
theorem existsRow738 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544513 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailHalfDisc), inferInstance, realises738⟩
-- 100000011011111100100000000100: omega-one-tail-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness740 : (T0Space TopologyByExample.OmegaOneTailCircle) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailCircle)) ∧
    (¬(T25Space TopologyByExample.OmegaOneTailCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailCircle)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (NormalSpace TopologyByExample.OmegaOneTailCircle) ∧
    (CompletelyNormalSpace TopologyByExample.OmegaOneTailCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailCircle)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailCircle) ∧ (¬(CompactSpace TopologyByExample.OmegaOneTailCircle))
    ∧ (¬(ParacompactSpace TopologyByExample.OmegaOneTailCircle)) := ⟨fact1820, fact1823, fact1825,
    fact1827, fact1831, fact1780, fact1783, fact1786, fact1785, fact1789, fact2206, fact1847,
    fact1856, fact1797, fact1796, fact1795, fact1829, fact2260, fact1782, fact1848, fact1850,
    fact1852, fact1854, fact1857, fact1860, fact1862, fact1864, fact1815, fact1777, fact1818⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises740 : Core.studyRow (TopologyByExample.OmegaOneTailCircle) = (fun i ↦ (134544769 :
    Nat).testBit i.val) :=
  Core.mk_realises 134544769 (dec_true fact1820) (dec_false fact1823) (dec_false fact1825)
    (dec_false fact1827) (dec_false fact1831) (dec_false fact1780) (dec_false fact1783) (dec_true
    fact1786) (dec_true fact1785) (dec_false fact1789) (dec_true fact2206) (dec_true fact1847)
    (dec_true fact1856) (dec_true fact1797) (dec_true fact1796) (dec_true fact1795) (dec_false
    fact1829) (dec_false fact2260) (dec_true fact1782) (dec_false fact1848) (dec_false fact1850)
    (dec_false fact1852) (dec_false fact1854) (dec_false fact1857) (dec_false fact1860) (dec_false
    fact1862) (dec_false fact1864) (dec_true fact1815) (dec_false fact1777) (dec_false fact1818)

/-- Existence of the indicated topological profile. -/
theorem existsRow740 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544769 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailCircle), inferInstance, realises740⟩
-- 100000000011011011100000000100: closed-extension(countable-power(omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness742 : (T0Space (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne)))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (ℕ → (TopologyByExample.OmegaOne))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))
    ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (ℕ → (TopologyByExample.OmegaOne))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))))) := ⟨fact2262,
    fact2270, fact2272, fact2273, fact2275, fact2282, fact2283, fact2287, fact2291, fact2292,
    fact2264, fact2263, fact2296, fact2298, fact2297, fact2302, fact2295, fact2294, fact2274,
    fact2303, fact2304, fact2305, fact2313, fact2315, fact2301, fact2317, fact2318, fact2320,
    fact2311, fact2312⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises742 : Core.studyRow (TopologyByExample.ClosedExtension (ℕ →
    (TopologyByExample.OmegaOne))) = (fun i ↦ (134704129 : Nat).testBit i.val) :=
  Core.mk_realises 134704129 (dec_true fact2262) (dec_false fact2270) (dec_false fact2272)
    (dec_false fact2273) (dec_false fact2275) (dec_false fact2282) (dec_false fact2283) (dec_false
    fact2287) (dec_false fact2291) (dec_false fact2292) (dec_true fact2264) (dec_true fact2263)
    (dec_false fact2296) (dec_true fact2298) (dec_true fact2297) (dec_false fact2302) (dec_true
    fact2295) (dec_true fact2294) (dec_true fact2274) (dec_false fact2303) (dec_false fact2304)
    (dec_false fact2305) (dec_false fact2313) (dec_false fact2315) (dec_false fact2301) (dec_false
    fact2317) (dec_false fact2318) (dec_true fact2320) (dec_false fact2311) (dec_false fact2312)

/-- Existence of the indicated topological profile. -/
theorem existsRow742 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134704129 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (ℕ → (TopologyByExample.OmegaOne))), inferInstance,
    realises742⟩
-- 111111111000000000010000000100: sum(knaster-kuratowski-fan, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness751 : (T0Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T1Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T2Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (T25Space ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne))) ∧ (RegularSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne))) ∧
    (CompletelyRegularSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (NormalSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KnasterKuratowskiFan)
    ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne))))
    := ⟨fact2321, fact2322, fact2323, fact2324, fact2325, fact2326, fact2327, fact2328, fact2329,
    fact2330, fact2332, fact2333, fact2334, fact2335, fact2336, fact2337, fact2338, fact2339,
    fact2340, fact2341, fact2342, fact2343, fact2344, fact2345, fact2346, fact2347, fact2348,
    fact2349, fact2350, fact2351⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises751 : Core.studyRow ((TopologyByExample.KnasterKuratowskiFan) ⊕
    (TopologyByExample.OmegaOne)) = (fun i ↦ (134742527 : Nat).testBit i.val) :=
  Core.mk_realises 134742527 (dec_true fact2321) (dec_true fact2322) (dec_true fact2323) (dec_true
    fact2324) (dec_true fact2325) (dec_true fact2326) (dec_true fact2327) (dec_true fact2328)
    (dec_true fact2329) (dec_false fact2330) (dec_false fact2332) (dec_false fact2333) (dec_false
    fact2334) (dec_false fact2335) (dec_false fact2336) (dec_false fact2337) (dec_false fact2338)
    (dec_false fact2339) (dec_false fact2340) (dec_true fact2341) (dec_false fact2342) (dec_false
    fact2343) (dec_false fact2344) (dec_false fact2345) (dec_false fact2346) (dec_false fact2347)
    (dec_false fact2348) (dec_true fact2349) (dec_false fact2350) (dec_false fact2351)

/-- Existence of the indicated topological profile. -/
theorem existsRow751 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742527 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterKuratowskiFan) ⊕ (TopologyByExample.OmegaOne)), inferInstance,
    realises751⟩
-- 000001111000000000000010000100: sum(indiscrete-pair, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness838 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (RegularSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.OmegaOne))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) := ⟨Shared03.fact1189, Shared03.fact1190, Shared03.fact1191,
    Shared03.fact1195, Shared03.fact1183, Shared03.fact1188, Shared03.fact1178, Shared03.fact1185,
    fact2352, Shared03.fact1187, fact2353, fact2354, fact2355, fact2356, fact2357, fact2358,
    fact2359, fact2360, fact2361, Shared03.fact1193, Shared03.fact1192, Shared03.fact1194,
    Shared03.fact1197, fact2362, Shared03.fact1182, Shared03.fact1184, Shared03.fact1177,
    Shared03.fact1181, Shared03.fact1176, Shared03.fact1186⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises838 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)) = (fun
    i ↦ (138412512 : Nat).testBit i.val) :=
  Core.mk_realises 138412512 (dec_false Shared03.fact1189) (dec_false Shared03.fact1190) (dec_false
    Shared03.fact1191) (dec_false Shared03.fact1195) (dec_false Shared03.fact1183) (dec_true
    Shared03.fact1188) (dec_true Shared03.fact1178) (dec_true Shared03.fact1185) (dec_true
    fact2352) (dec_false Shared03.fact1187) (dec_false fact2353) (dec_false fact2354) (dec_false
    fact2355) (dec_false fact2356) (dec_false fact2357) (dec_false fact2358) (dec_false fact2359)
    (dec_false fact2360) (dec_false fact2361) (dec_false Shared03.fact1193) (dec_false
    Shared03.fact1192) (dec_false Shared03.fact1194) (dec_true Shared03.fact1197) (dec_false
    fact2362) (dec_false Shared03.fact1182) (dec_false Shared03.fact1184) (dec_false
    Shared03.fact1177) (dec_true Shared03.fact1181) (dec_false Shared03.fact1176) (dec_false
    Shared03.fact1186)

/-- Existence of the indicated topological profile. -/
theorem existsRow838 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (138412512 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)), inferInstance, realises838⟩
-- 111111111000000000011110000100: sum(omega-one, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness842 : (T0Space ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧
    (T25Space ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (RegularSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧
    (CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (CompletelyNormalSpace ((TopologyByExample.OmegaOne) ⊕
    (ℚ))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne)
    ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧ (ZeroDimensionalSpace ((TopologyByExample.OmegaOne) ⊕
    (ℚ))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOne) ⊕ (ℚ)))) := ⟨fact2363, fact2364, fact2365, fact2366, fact2367,
    fact2368, fact2369, fact2370, fact2371, fact2372, fact2374, fact2375, fact2376, fact2377,
    fact2378, fact2379, fact2380, fact2381, fact2382, fact2383, fact2384, fact2385, fact2386,
    fact2387, fact2388, fact2389, fact2390, fact2391, fact2392, fact2393⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises842 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕ (ℚ)) = (fun i ↦ (142082559 :
    Nat).testBit i.val) :=
  Core.mk_realises 142082559 (dec_true fact2363) (dec_true fact2364) (dec_true fact2365) (dec_true
    fact2366) (dec_true fact2367) (dec_true fact2368) (dec_true fact2369) (dec_true fact2370)
    (dec_true fact2371) (dec_false fact2372) (dec_false fact2374) (dec_false fact2375) (dec_false
    fact2376) (dec_false fact2377) (dec_false fact2378) (dec_false fact2379) (dec_false fact2380)
    (dec_false fact2381) (dec_false fact2382) (dec_true fact2383) (dec_true fact2384) (dec_true
    fact2385) (dec_true fact2386) (dec_false fact2387) (dec_false fact2388) (dec_false fact2389)
    (dec_false fact2390) (dec_true fact2391) (dec_false fact2392) (dec_false fact2393)

/-- Existence of the indicated topological profile. -/
theorem existsRow842 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142082559 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (ℚ)), inferInstance, realises842⟩
-- 100000000000000000000001000100: sum(khalimsky-line, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness844 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))
    ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(RegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)))) := ⟨fact2394, fact2395,
    fact2396, fact2397, fact2398, fact2399, fact2400, fact2401, fact2402, fact2403, fact2404,
    fact2405, fact2406, fact2407, fact2408, fact2409, fact2410, fact2411, fact2412, fact2413,
    fact2414, fact2415, fact2416, fact2417, fact2418, fact2419, fact2420, fact2421, fact2422,
    fact2423⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises844 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.OmegaOne)) = (fun i ↦ (142606337 : Nat).testBit i.val) :=
  Core.mk_realises 142606337 (dec_true fact2394) (dec_false fact2395) (dec_false fact2396)
    (dec_false fact2397) (dec_false fact2398) (dec_false fact2399) (dec_false fact2400) (dec_false
    fact2401) (dec_false fact2402) (dec_false fact2403) (dec_false fact2404) (dec_false fact2405)
    (dec_false fact2406) (dec_false fact2407) (dec_false fact2408) (dec_false fact2409) (dec_false
    fact2410) (dec_false fact2411) (dec_false fact2412) (dec_false fact2413) (dec_false fact2414)
    (dec_false fact2415) (dec_false fact2416) (dec_true fact2417) (dec_false fact2418) (dec_false
    fact2419) (dec_false fact2420) (dec_true fact2421) (dec_false fact2422) (dec_false fact2423)

/-- Existence of the indicated topological profile. -/
theorem existsRow844 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142606337 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.OmegaOne)), inferInstance, realises844⟩
-- 100000010000010000000001000100: sum( omega-one-tail-khalimsky-omega-one,
--   omega-one-tail-khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness850 : (T0Space ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(T2Space
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne)
    ⊕ (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne)
    ⊕ (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(CompactSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) := ⟨fact2424, fact2425, fact2426,
    fact2427, fact2428, fact2429, fact2430, fact2431, fact2432, fact2433, fact2434, fact2435,
    fact2436, fact2437, fact2438, fact2439, fact2440, fact2441, fact2442, fact2443, fact2444,
    fact2445, fact2446, fact2447, fact2448, fact2449, fact2450, fact2451, fact2452, fact2453⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises850 : Core.studyRow ((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) = (fun i ↦ (142614657 : Nat).testBit i.val)
    :=
  Core.mk_realises 142614657 (dec_true fact2424) (dec_false fact2425) (dec_false fact2426)
    (dec_false fact2427) (dec_false fact2428) (dec_false fact2429) (dec_false fact2430) (dec_true
    fact2431) (dec_false fact2432) (dec_false fact2433) (dec_false fact2434) (dec_false fact2435)
    (dec_false fact2436) (dec_true fact2437) (dec_false fact2438) (dec_false fact2439) (dec_false
    fact2440) (dec_false fact2441) (dec_false fact2442) (dec_false fact2443) (dec_false fact2444)
    (dec_false fact2445) (dec_false fact2446) (dec_true fact2447) (dec_false fact2448) (dec_false
    fact2449) (dec_false fact2450) (dec_true fact2451) (dec_false fact2452) (dec_false fact2453)

/-- Existence of the indicated topological profile. -/
theorem existsRow850 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142614657 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)), inferInstance, realises850⟩
-- 100000010000011000000001000100: sum( finite-discrete, closed-extension(
--   omega-one-tail-khalimsky-omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness852 : (T0Space ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(T1Space ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(T2Space ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(T25Space ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(RegularSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(CompletelyRegularSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (NormalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(CompletelyNormalSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(PreconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (LocallyPathConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TotallySeparatedSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (TopologyByExample.ScatteredSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) ∧
    (¬(ParacompactSpace ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))))) := ⟨fact2455, fact2457, fact2459,
    fact2461, fact2463, fact2465, fact2467, fact2470, fact2475, fact2477, fact2481, fact2485,
    fact2486, fact2489, fact2490, fact2492, fact2493, fact2494, fact2484, fact2496, fact2498,
    fact2500, fact2502, fact2483, fact2504, fact2506, fact2508, fact2512, fact2514, fact2516⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises852 : Core.studyRow ((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) = (fun i ↦ (142631041 : Nat).testBit i.val)
    :=
  Core.mk_realises 142631041 (dec_true fact2455) (dec_false fact2457) (dec_false fact2459)
    (dec_false fact2461) (dec_false fact2463) (dec_false fact2465) (dec_false fact2467) (dec_true
    fact2470) (dec_false fact2475) (dec_false fact2477) (dec_false fact2481) (dec_false fact2485)
    (dec_false fact2486) (dec_true fact2489) (dec_true fact2490) (dec_false fact2492) (dec_false
    fact2493) (dec_false fact2494) (dec_false fact2484) (dec_false fact2496) (dec_false fact2498)
    (dec_false fact2500) (dec_false fact2502) (dec_true fact2483) (dec_false fact2504) (dec_false
    fact2506) (dec_false fact2508) (dec_true fact2512) (dec_false fact2514) (dec_false fact2516)

/-- Existence of the indicated topological profile. -/
theorem existsRow852 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142631041 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))), inferInstance, realises852⟩
-- 100000000010010000100001000100: product(khalimsky-omega-one, omega-one-tail-khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness858 : (T0Space ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(T2Space ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (PreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)))) := ⟨fact2517, fact2519, fact2520,
    fact2521, fact2522, fact2523, fact2524, fact2525, fact2526, fact2527, fact2528, fact2529,
    fact2530, fact2531, fact2532, fact2533, fact2534, fact2535, fact2536, fact2537, fact2538,
    fact2539, fact2540, fact2541, fact2542, fact2543, fact2544, fact2545, fact2546, fact2547⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises858 : Core.studyRow ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) = (fun i ↦ (142877697 : Nat).testBit i.val)
    :=
  Core.mk_realises 142877697 (dec_true fact2517) (dec_false fact2519) (dec_false fact2520)
    (dec_false fact2521) (dec_false fact2522) (dec_false fact2523) (dec_false fact2524) (dec_false
    fact2525) (dec_false fact2526) (dec_false fact2527) (dec_true fact2528) (dec_false fact2529)
    (dec_false fact2530) (dec_true fact2531) (dec_false fact2532) (dec_false fact2533) (dec_false
    fact2534) (dec_false fact2535) (dec_true fact2536) (dec_false fact2537) (dec_false fact2538)
    (dec_false fact2539) (dec_false fact2540) (dec_true fact2541) (dec_false fact2542) (dec_false
    fact2543) (dec_false fact2544) (dec_true fact2545) (dec_false fact2546) (dec_false fact2547)

/-- Existence of the indicated topological profile. -/
theorem existsRow858 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142877697 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.OmegaOneTailKhalimskyOmegaOne)),
    inferInstance, realises858⟩
-- 100000010011010000100001000100: omega-one-tail-khalimsky-omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness860 : (T0Space TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne) ∧
    (¬(CompactSpace TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailKhalimskyOmegaOne)) := ⟨Shared01.fact598, Shared01.fact600,
    Shared01.fact601, Shared01.fact605, Shared01.fact590, Shared01.fact596, Shared01.fact581,
    fact683, Shared01.fact577, Shared01.fact592, Shared01.fact583, Shared01.fact582, fact2548,
    Shared01.fact574, Shared01.fact575, fact693, Shared01.fact572, fact2549, Shared01.fact579,
    Shared01.fact603, Shared01.fact602, Shared01.fact604, Shared01.fact587, Shared01.fact597,
    Shared01.fact588, Shared01.fact593, Shared01.fact576, Shared01.fact586, Shared01.fact573,
    Shared01.fact594⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises860 : Core.studyRow (TopologyByExample.OmegaOneTailKhalimskyOmegaOne) = (fun i ↦
    (142879873 : Nat).testBit i.val) :=
  Core.mk_realises 142879873 (dec_true Shared01.fact598) (dec_false Shared01.fact600) (dec_false
    Shared01.fact601) (dec_false Shared01.fact605) (dec_false Shared01.fact590) (dec_false
    Shared01.fact596) (dec_false Shared01.fact581) (dec_true fact683) (dec_false Shared01.fact577)
    (dec_false Shared01.fact592) (dec_true Shared01.fact583) (dec_true Shared01.fact582) (dec_false
    fact2548) (dec_true Shared01.fact574) (dec_false Shared01.fact575) (dec_false fact693)
    (dec_false Shared01.fact572) (dec_false fact2549) (dec_true Shared01.fact579) (dec_false
    Shared01.fact603) (dec_false Shared01.fact602) (dec_false Shared01.fact604) (dec_false
    Shared01.fact587) (dec_true Shared01.fact597) (dec_false Shared01.fact588) (dec_false
    Shared01.fact593) (dec_false Shared01.fact576) (dec_true Shared01.fact586) (dec_false
    Shared01.fact573) (dec_false Shared01.fact594)

/-- Existence of the indicated topological profile. -/
theorem existsRow860 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142879873 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailKhalimskyOmegaOne), inferInstance, realises860⟩
-- 100000000011011011100001000100: closed-extension(omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness865 : (T0Space (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)))) := ⟨fact2550, fact2551,
    fact2552, fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2561,
    fact2560, fact2562, fact2564, fact2563, fact2565, fact2567, fact2566, fact2569, fact2570,
    fact2571, fact2572, fact2573, fact2574, fact2575, fact2576, fact2577, fact2580, fact2581,
    fact2582⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises865 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOne)) = (fun i ↦ (143092737 : Nat).testBit i.val) :=
  Core.mk_realises 143092737 (dec_true fact2550) (dec_false fact2551) (dec_false fact2552)
    (dec_false fact2553) (dec_false fact2554) (dec_false fact2555) (dec_false fact2556) (dec_false
    fact2557) (dec_false fact2558) (dec_false fact2559) (dec_true fact2561) (dec_true fact2560)
    (dec_false fact2562) (dec_true fact2564) (dec_true fact2563) (dec_false fact2565) (dec_true
    fact2567) (dec_true fact2566) (dec_true fact2569) (dec_false fact2570) (dec_false fact2571)
    (dec_false fact2572) (dec_false fact2573) (dec_true fact2574) (dec_false fact2575) (dec_false
    fact2576) (dec_false fact2577) (dec_true fact2580) (dec_false fact2581) (dec_false fact2582)

/-- Existence of the indicated topological profile. -/
theorem existsRow865 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (143092737 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OmegaOne)), inferInstance, realises865⟩
-- 111111111000000000011111000100: omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness880 : (T0Space TopologyByExample.OmegaOne) ∧ (T1Space TopologyByExample.OmegaOne) ∧
    (T2Space TopologyByExample.OmegaOne) ∧ (T25Space TopologyByExample.OmegaOne) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOne) ∧ (RegularSpace
    TopologyByExample.OmegaOne) ∧ (CompletelyRegularSpace TopologyByExample.OmegaOne) ∧
    (NormalSpace TopologyByExample.OmegaOne) ∧ (CompletelyNormalSpace TopologyByExample.OmegaOne) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.OmegaOne)) ∧ (¬(PreconnectedSpace
    TopologyByExample.OmegaOne)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOne)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOne)) ∧ (¬(LocallyConnectedSpace TopologyByExample.OmegaOne)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.OmegaOne)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.OmegaOne)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.OmegaOne)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.OmegaOne)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.OmegaOne)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.OmegaOne) ∧
    (TotallyDisconnectedSpace TopologyByExample.OmegaOne) ∧ (TotallySeparatedSpace
    TopologyByExample.OmegaOne) ∧ (ZeroDimensionalSpace TopologyByExample.OmegaOne) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.OmegaOne) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOne)) ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.OmegaOne))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OmegaOne)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OmegaOne) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOne)) ∧ (¬(ParacompactSpace TopologyByExample.OmegaOne)) :=
    ⟨Shared03.fact1152, Shared03.fact1165, Shared03.fact1141, Shared03.fact1173, Shared03.fact1153,
    Shared03.fact1143, Shared03.fact1144, Shared03.fact1157, Shared03.fact1156, Shared03.fact1136,
    Shared01.fact553, fact850, fact849, Shared01.fact563, Shared01.fact564, Shared01.fact561,
    fact2583, fact2584, Shared01.fact567, Shared03.fact1170, Shared03.fact1168, Shared01.fact570,
    Shared03.fact1196, Shared03.fact1151, Shared01.fact558, Shared03.fact1137, Shared03.fact1138,
    Shared03.fact1149, Shared03.fact1159, Shared03.fact1160⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises880 : Core.studyRow (TopologyByExample.OmegaOne) = (fun i ↦ (150471167 :
    Nat).testBit i.val) :=
  Core.mk_realises 150471167 (dec_true Shared03.fact1152) (dec_true Shared03.fact1165) (dec_true
    Shared03.fact1141) (dec_true Shared03.fact1173) (dec_true Shared03.fact1153) (dec_true
    Shared03.fact1143) (dec_true Shared03.fact1144) (dec_true Shared03.fact1157) (dec_true
    Shared03.fact1156) (dec_false Shared03.fact1136) (dec_false Shared01.fact553) (dec_false
    fact850) (dec_false fact849) (dec_false Shared01.fact563) (dec_false Shared01.fact564)
    (dec_false Shared01.fact561) (dec_false fact2583) (dec_false fact2584) (dec_false
    Shared01.fact567) (dec_true Shared03.fact1170) (dec_true Shared03.fact1168) (dec_true
    Shared01.fact570) (dec_true Shared03.fact1196) (dec_true Shared03.fact1151) (dec_false
    Shared01.fact558) (dec_false Shared03.fact1137) (dec_false Shared03.fact1138) (dec_true
    Shared03.fact1149) (dec_false Shared03.fact1159) (dec_false Shared03.fact1160)

/-- Existence of the indicated topological profile. -/
theorem existsRow880 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (150471167 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOne), inferInstance, realises880⟩
-- 000000000000010000000000000101: sum(odd-even, cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness931 : (¬(T0Space ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(T1Space
    ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(T2Space ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(T25Space ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(RegularSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(CompletelyRegularSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(NormalSpace
    ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(CompletelyNormalSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(PerfectlyNormalSpace ((ℕ × WithTopology
    Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(PreconnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ × WithTopology Bool ⊤)
    ⊕ (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (LocallyConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ))) ∧ (¬(LocallyPathConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ × WithTopology
    Bool ⊤) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(TotallyDisconnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(TotallySeparatedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(ZeroDimensionalSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(DiscreteTopology ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (CofiniteTopology ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ × WithTopology Bool
    ⊤) ⊕ (CofiniteTopology ℕ))) ∧ (¬(CompactSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology
    ℕ)))) ∧ (ParacompactSpace ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ))) := ⟨fact2585,
    fact2586, fact2587, fact2588, fact2589, fact2590, fact2591, fact2592, fact2593, fact2594,
    fact2596, fact2597, fact2598, fact2599, fact2600, fact2601, fact2602, fact2603, fact2604,
    fact2605, fact2606, fact2607, fact2608, fact2609, fact2610, fact2611, fact2612, fact2613,
    fact2614, fact2615⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises931 : Core.studyRow ((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)) = (fun i ↦
    (671096832 : Nat).testBit i.val) :=
  Core.mk_realises 671096832 (dec_false fact2585) (dec_false fact2586) (dec_false fact2587)
    (dec_false fact2588) (dec_false fact2589) (dec_false fact2590) (dec_false fact2591) (dec_false
    fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2596) (dec_false fact2597)
    (dec_false fact2598) (dec_true fact2599) (dec_false fact2600) (dec_false fact2601) (dec_false
    fact2602) (dec_false fact2603) (dec_false fact2604) (dec_false fact2605) (dec_false fact2606)
    (dec_false fact2607) (dec_false fact2608) (dec_false fact2609) (dec_false fact2610) (dec_false
    fact2611) (dec_false fact2612) (dec_true fact2613) (dec_false fact2614) (dec_true fact2615)

/-- Existence of the indicated topological profile. -/
theorem existsRow931 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096832 : Nat).testBit i.val) :=
  ⟨((ℕ × WithTopology Bool ⊤) ⊕ (CofiniteTopology ℕ)), inferInstance, realises931⟩
-- 000000010000010000000000000101: sum(open-extension(kirch-space), odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness934 : (¬(T0Space ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))
    ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T1Space ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(T25Space ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (NormalSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕
    (ℕ × WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (ParacompactSpace ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕
    (ℕ × WithTopology Bool ⊤))) := ⟨fact2616, fact2617, fact2618, fact2619, fact2620, fact2621,
    fact2622, fact2623, fact311, fact2624, fact2626, fact2627, fact2630, fact333, fact337,
    fact2631, fact2632, fact2633, fact2625, fact2634, fact2635, fact2636, fact2637, fact2638,
    fact2628, fact2639, fact2640, fact2641, fact2642, fact2643⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises934 : Core.studyRow ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)) = (fun i ↦ (671096960 :
    Nat).testBit i.val) :=
  Core.mk_realises 671096960 (dec_false fact2616) (dec_false fact2617) (dec_false fact2618)
    (dec_false fact2619) (dec_false fact2620) (dec_false fact2621) (dec_false fact2622) (dec_true
    fact2623) (dec_false fact311) (dec_false fact2624) (dec_false fact2626) (dec_false fact2627)
    (dec_false fact2630) (dec_true fact333) (dec_false fact337) (dec_false fact2631) (dec_false
    fact2632) (dec_false fact2633) (dec_false fact2625) (dec_false fact2634) (dec_false fact2635)
    (dec_false fact2636) (dec_false fact2637) (dec_false fact2638) (dec_false fact2628) (dec_false
    fact2639) (dec_false fact2640) (dec_true fact2641) (dec_false fact2642) (dec_true fact2643)

/-- Existence of the indicated topological profile. -/
theorem existsRow934 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096960 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)),
    inferInstance, realises934⟩
-- 000000010011010000000000000101: indiscrete-tail-blowup( uniform-cone( sum( open-extension(
--   kirch-space), odd-even)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness960 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) := ⟨fact2645, fact2646,
    fact2650, fact2651, fact2652, fact2654, fact2656, fact2660, fact2662, fact2664, fact2666,
    fact2648, fact2649, fact2668, fact2670, fact2671, fact2672, fact2673, fact2674, fact2675,
    fact2676, fact2677, fact2678, fact2679, fact2682, fact2683, fact2684, fact2686, fact2688,
    fact2690⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises960 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) = (fun i ↦ (671100032 :
    Nat).testBit i.val) :=
  Core.mk_realises 671100032 (dec_false fact2645) (dec_false fact2646) (dec_false fact2650)
    (dec_false fact2651) (dec_false fact2652) (dec_false fact2654) (dec_false fact2656) (dec_true
    fact2660) (dec_false fact2662) (dec_false fact2664) (dec_true fact2666) (dec_true fact2648)
    (dec_false fact2649) (dec_true fact2668) (dec_false fact2670) (dec_false fact2671) (dec_false
    fact2672) (dec_false fact2673) (dec_false fact2674) (dec_false fact2675) (dec_false fact2676)
    (dec_false fact2677) (dec_false fact2678) (dec_false fact2679) (dec_false fact2682) (dec_false
    fact2683) (dec_false fact2684) (dec_true fact2686) (dec_false fact2688) (dec_true fact2690)

/-- Existence of the indicated topological profile. -/
theorem existsRow960 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100032 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))), inferInstance, realises960⟩
-- 000000010011110000000000000101: uniform-cone(sum(open-extension(kirch-space), odd-even))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness970 : (¬(T0Space (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤))))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))) := ⟨fact2691, fact2692,
    fact2693, fact2694, fact2695, fact2653, fact2655, fact2659, fact2661, fact2663, fact2665,
    fact2647, fact2696, fact2667, fact2669, fact2697, fact2698, fact2699, fact2700, fact2701,
    fact2702, fact2703, fact2704, fact2705, fact2707, fact2706, fact2708, fact2685, fact2687,
    fact2689⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises970 : Core.studyRow (TopologyByExample.UniformCone
    ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)) ⊕ (ℕ × WithTopology Bool ⊤)))
    = (fun i ↦ (671104128 : Nat).testBit i.val) :=
  Core.mk_realises 671104128 (dec_false fact2691) (dec_false fact2692) (dec_false fact2693)
    (dec_false fact2694) (dec_false fact2695) (dec_false fact2653) (dec_false fact2655) (dec_true
    fact2659) (dec_false fact2661) (dec_false fact2663) (dec_true fact2665) (dec_true fact2647)
    (dec_true fact2696) (dec_true fact2667) (dec_false fact2669) (dec_false fact2697) (dec_false
    fact2698) (dec_false fact2699) (dec_false fact2700) (dec_false fact2701) (dec_false fact2702)
    (dec_false fact2703) (dec_false fact2704) (dec_false fact2705) (dec_false fact2707) (dec_false
    fact2706) (dec_false fact2708) (dec_true fact2685) (dec_false fact2687) (dec_true fact2689)

/-- Existence of the indicated topological profile. -/
theorem existsRow970 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104128 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))
    ⊕ (ℕ × WithTopology Bool ⊤))), inferInstance, realises970⟩
-- 000001110000011000000000000101: sum(odd-even, continuum-cube)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness985 : (¬(T0Space ((ℕ × WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube))))
    ∧ (¬(T1Space ((ℕ × WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(T2Space ((ℕ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(T25Space ((ℕ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (RegularSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (CompletelyRegularSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (NormalSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(CompletelyNormalSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PerfectlyNormalSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(PreconnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (LocallyConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (LocallyPathConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallyDisconnectedSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(TotallySeparatedSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (¬(ZeroDimensionalSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(DiscreteTopology ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube))) ∧ (¬(CompactSpace ((ℕ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)))) ∧ (ParacompactSpace ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube))) := ⟨fact2709, fact2710, fact2711, fact2712, fact2713,
    fact2714, fact2715, fact2716, fact2717, fact2718, fact2719, fact2720, fact2721, fact2722,
    fact2724, fact2725, fact2726, fact2727, fact2728, fact2729, fact2730, fact2731, fact2732,
    fact2733, fact2734, fact2735, fact2736, fact2737, fact2738, fact2739⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises985 : Core.studyRow ((ℕ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.ContinuumCube)) = (fun i ↦ (671113440 : Nat).testBit i.val) :=
  Core.mk_realises 671113440 (dec_false fact2709) (dec_false fact2710) (dec_false fact2711)
    (dec_false fact2712) (dec_false fact2713) (dec_true fact2714) (dec_true fact2715) (dec_true
    fact2716) (dec_false fact2717) (dec_false fact2718) (dec_false fact2719) (dec_false fact2720)
    (dec_false fact2721) (dec_true fact2722) (dec_true fact2724) (dec_false fact2725) (dec_false
    fact2726) (dec_false fact2727) (dec_false fact2728) (dec_false fact2729) (dec_false fact2730)
    (dec_false fact2731) (dec_false fact2732) (dec_false fact2733) (dec_false fact2734) (dec_false
    fact2735) (dec_false fact2736) (dec_true fact2737) (dec_false fact2738) (dec_true fact2739)

/-- Existence of the indicated topological profile. -/
theorem existsRow985 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113440 : Nat).testBit i.val) :=
  ⟨((ℕ × WithTopology Bool ⊤) ⊕ (TopologyByExample.ContinuumCube)), inferInstance, realises985⟩
-- 000001111000000000000010000101: sum(fort-uncountable, odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1109 : (¬(T0Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤))) ∧ (CompletelyRegularSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤))) ∧ (NormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology
    Bool ⊤))) ∧ (CompletelyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology
    Bool ⊤))) ∧ (¬(PerfectlyNormalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(PreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ
    × WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint (WithDiscreteTopology
    ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((OnePoint (WithDiscreteTopology ℝ)) ⊕
    (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace ((OnePoint
    (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤))) := ⟨fact2740, fact2741, fact2742,
    fact2743, fact2744, fact2745, fact2746, fact2747, fact2748, fact2749, fact2751, fact2752,
    fact2753, fact2754, fact2755, fact2756, fact2757, fact2758, fact2759, fact2760, fact2761,
    fact2762, fact2763, fact2764, fact2765, fact2766, fact2767, fact2768, fact2769, fact2770⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1109 : Core.studyRow ((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool
    ⊤)) = (fun i ↦ (675283424 : Nat).testBit i.val) :=
  Core.mk_realises 675283424 (dec_false fact2740) (dec_false fact2741) (dec_false fact2742)
    (dec_false fact2743) (dec_false fact2744) (dec_true fact2745) (dec_true fact2746) (dec_true
    fact2747) (dec_true fact2748) (dec_false fact2749) (dec_false fact2751) (dec_false fact2752)
    (dec_false fact2753) (dec_false fact2754) (dec_false fact2755) (dec_false fact2756) (dec_false
    fact2757) (dec_false fact2758) (dec_false fact2759) (dec_false fact2760) (dec_false fact2761)
    (dec_false fact2762) (dec_true fact2763) (dec_false fact2764) (dec_false fact2765) (dec_false
    fact2766) (dec_false fact2767) (dec_true fact2768) (dec_false fact2769) (dec_true fact2770)

/-- Existence of the indicated topological profile. -/
theorem existsRow1109 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (675283424 : Nat).testBit i.val) :=
  ⟨((OnePoint (WithDiscreteTopology ℝ)) ⊕ (ℕ × WithTopology Bool ⊤)), inferInstance, realises1109⟩
-- 000001111100000000000010000101: countable-power(odd-even)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1110 : (¬(T0Space (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T1Space (ℕ → (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(T2Space (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(T25Space (ℕ → (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (ℕ → (ℕ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace (ℕ → (ℕ × WithTopology Bool ⊤))) ∧
    (CompletelyRegularSpace (ℕ → (ℕ × WithTopology Bool ⊤))) ∧ (NormalSpace (ℕ → (ℕ × WithTopology
    Bool ⊤))) ∧ (CompletelyNormalSpace (ℕ → (ℕ × WithTopology Bool ⊤))) ∧ (PerfectlyNormalSpace (ℕ
    → (ℕ × WithTopology Bool ⊤))) ∧ (¬(PreconnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(LocallyConnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace (ℕ →
    (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ → (ℕ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace (ℕ → (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace (ℕ →
    (ℕ × WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace (ℕ → (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ScatteredSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology (ℕ
    → (ℕ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℕ → (ℕ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → (ℕ × WithTopology Bool ⊤))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (ℕ → (ℕ × WithTopology Bool ⊤))) ∧
    (¬(CompactSpace (ℕ → (ℕ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace (ℕ → (ℕ × WithTopology
    Bool ⊤))) := ⟨fact2771, fact2772, fact2773, fact2774, fact2775, fact2776, fact2777, fact2783,
    fact2786, fact2785, fact2787, fact2788, fact2789, fact2790, fact2791, fact2792, fact2793,
    fact2795, fact2796, fact2797, fact2798, fact2799, fact2800, fact2801, fact2802, fact2803,
    fact2804, fact2807, fact2808, fact2809⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1110 : Core.studyRow (ℕ → (ℕ × WithTopology Bool ⊤)) = (fun i ↦ (675283936 :
    Nat).testBit i.val) :=
  Core.mk_realises 675283936 (dec_false fact2771) (dec_false fact2772) (dec_false fact2773)
    (dec_false fact2774) (dec_false fact2775) (dec_true fact2776) (dec_true fact2777) (dec_true
    fact2783) (dec_true fact2786) (dec_true fact2785) (dec_false fact2787) (dec_false fact2788)
    (dec_false fact2789) (dec_false fact2790) (dec_false fact2791) (dec_false fact2792) (dec_false
    fact2793) (dec_false fact2795) (dec_false fact2796) (dec_false fact2797) (dec_false fact2798)
    (dec_false fact2799) (dec_true fact2800) (dec_false fact2801) (dec_false fact2802) (dec_false
    fact2803) (dec_false fact2804) (dec_true fact2807) (dec_false fact2808) (dec_true fact2809)

/-- Existence of the indicated topological profile. -/
theorem existsRow1110 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (675283936 : Nat).testBit i.val) :=
  ⟨(ℕ → (ℕ × WithTopology Bool ⊤)), inferInstance, realises1110⟩
-- 000001111100011000000010000101: odd-even

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1111 : (¬(T0Space (ℕ × WithTopology Bool ⊤))) ∧ (¬(T1Space (ℕ × WithTopology Bool
    ⊤))) ∧ (¬(T2Space (ℕ × WithTopology Bool ⊤))) ∧ (¬(T25Space (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (ℕ × WithTopology Bool ⊤))) ∧ (RegularSpace (ℕ
    × WithTopology Bool ⊤)) ∧ (CompletelyRegularSpace (ℕ × WithTopology Bool ⊤)) ∧ (NormalSpace (ℕ
    × WithTopology Bool ⊤)) ∧ (CompletelyNormalSpace (ℕ × WithTopology Bool ⊤)) ∧
    (PerfectlyNormalSpace (ℕ × WithTopology Bool ⊤)) ∧ (¬(PreconnectedSpace (ℕ × WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (ℕ × WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace (ℕ
    × WithTopology Bool ⊤)) ∧ (LocallyPathConnectedSpace (ℕ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.HasDispersionPoint (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TotallyDisconnectedSpace (ℕ × WithTopology Bool ⊤))) ∧ (¬(TotallySeparatedSpace (ℕ ×
    WithTopology Bool ⊤))) ∧ (ZeroDimensionalSpace (ℕ × WithTopology Bool ⊤)) ∧
    (¬(TopologyByExample.ScatteredSpace (ℕ × WithTopology Bool ⊤))) ∧ (¬(DiscreteTopology (ℕ ×
    WithTopology Bool ⊤))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℕ × WithTopology Bool ⊤))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℕ × WithTopology Bool ⊤))) ∧
    (TopologyByExample.CountablyMetacompactSpace (ℕ × WithTopology Bool ⊤)) ∧ (¬(CompactSpace (ℕ ×
    WithTopology Bool ⊤))) ∧ (ParacompactSpace (ℕ × WithTopology Bool ⊤)) := ⟨Shared03.fact710,
    Shared03.fact711, Shared03.fact712, Shared03.fact716, Shared03.fact692, Shared03.fact705,
    Shared03.fact682, Shared03.fact697, Shared03.fact677, fact2810, Shared03.fact685,
    Shared03.fact702, fact2811, fact332, fact2723, Shared03.fact693, fact2812, fact2813,
    Shared03.fact708, Shared03.fact714, Shared03.fact713, Shared03.fact715, Shared03.fact717,
    Shared03.fact706, Shared03.fact691, Shared03.fact694, Shared03.fact674, Shared03.fact690,
    Shared03.fact673, Shared03.fact700⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1111 : Core.studyRow (ℕ × WithTopology Bool ⊤) = (fun i ↦ (675308512 :
    Nat).testBit i.val) :=
  Core.mk_realises 675308512 (dec_false Shared03.fact710) (dec_false Shared03.fact711) (dec_false
    Shared03.fact712) (dec_false Shared03.fact716) (dec_false Shared03.fact692) (dec_true
    Shared03.fact705) (dec_true Shared03.fact682) (dec_true Shared03.fact697) (dec_true
    Shared03.fact677) (dec_true fact2810) (dec_false Shared03.fact685) (dec_false Shared03.fact702)
    (dec_false fact2811) (dec_true fact332) (dec_true fact2723) (dec_false Shared03.fact693)
    (dec_false fact2812) (dec_false fact2813) (dec_false Shared03.fact708) (dec_false
    Shared03.fact714) (dec_false Shared03.fact713) (dec_false Shared03.fact715) (dec_true
    Shared03.fact717) (dec_false Shared03.fact706) (dec_false Shared03.fact691) (dec_false
    Shared03.fact694) (dec_false Shared03.fact674) (dec_true Shared03.fact690) (dec_false
    Shared03.fact673) (dec_true Shared03.fact700)

/-- Existence of the indicated topological profile. -/
theorem existsRow1111 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (675308512 : Nat).testBit i.val) :=
  ⟨(ℕ × WithTopology Bool ⊤), inferInstance, realises1111⟩
-- 000000011011010000100000000111: wedge( sierpinski-space, open-extension(
--   omega-one-tail-bernstein-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1337 : (¬(T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete)))) := ⟨fact2816, fact2818, fact2820,
    fact2822, fact2824, fact2826, fact2828, fact2830, fact2832, fact2834, fact2836, fact2838,
    fact2839, fact2841, fact2843, fact2845, fact2851, fact2852, fact2854, fact2856, fact2858,
    fact2860, fact2862, fact2864, fact2866, fact2868, fact2870, fact2873, fact2875, fact2877⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1337 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailBernsteinIndiscrete))) = (fun i
    ↦ (939797888 : Nat).testBit i.val) :=
  Core.mk_realises 939797888 (dec_false fact2816) (dec_false fact2818) (dec_false fact2820)
    (dec_false fact2822) (dec_false fact2824) (dec_false fact2826) (dec_false fact2828) (dec_true
    fact2830) (dec_true fact2832) (dec_false fact2834) (dec_true fact2836) (dec_true fact2838)
    (dec_false fact2839) (dec_true fact2841) (dec_false fact2843) (dec_false fact2845) (dec_false
    fact2851) (dec_false fact2852) (dec_true fact2854) (dec_false fact2856) (dec_false fact2858)
    (dec_false fact2860) (dec_false fact2862) (dec_false fact2864) (dec_false fact2866) (dec_false
    fact2868) (dec_false fact2870) (dec_true fact2873) (dec_true fact2875) (dec_true fact2877)

/-- Existence of the indicated topological profile. -/
theorem existsRow1337 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797888 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailBernsteinIndiscrete))), inferInstance, realises1337⟩
-- 000000010011011000100000000111: closed-extension(open-extension(odd-even))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1349 : (¬(T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ ×
    WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension
    (ℕ × WithTopology Bool ⊤)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤)))) ∧ (CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool
    ⊤)))) ∧ (ParacompactSpace (TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension
    (ℕ × WithTopology Bool ⊤)))) := ⟨fact2879, fact2880, fact2884, fact2885, fact2893, fact2899,
    fact2900, fact2903, fact2906, fact2907, fact2908, fact2881, fact2883, fact2910, fact2909,
    fact2911, fact2891, fact2913, fact2887, fact2914, fact2915, fact2916, fact2917, fact2919,
    fact2920, fact2921, fact2924, fact2928, fact2930, fact2931⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1349 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))) = (fun i ↦ (939814016 :
    Nat).testBit i.val) :=
  Core.mk_realises 939814016 (dec_false fact2879) (dec_false fact2880) (dec_false fact2884)
    (dec_false fact2885) (dec_false fact2893) (dec_false fact2899) (dec_false fact2900) (dec_true
    fact2903) (dec_false fact2906) (dec_false fact2907) (dec_true fact2908) (dec_true fact2881)
    (dec_false fact2883) (dec_true fact2910) (dec_true fact2909) (dec_false fact2911) (dec_false
    fact2891) (dec_false fact2913) (dec_true fact2887) (dec_false fact2914) (dec_false fact2915)
    (dec_false fact2916) (dec_false fact2917) (dec_false fact2919) (dec_false fact2920) (dec_false
    fact2921) (dec_false fact2924) (dec_true fact2928) (dec_true fact2930) (dec_true fact2931)

/-- Existence of the indicated topological profile. -/
theorem existsRow1349 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939814016 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OpenExtension (ℕ × WithTopology Bool ⊤))),
    inferInstance, realises1349⟩
-- 100000011011000011100001000111: open-extension(omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1430 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOne))) := ⟨fact2932, fact2933,
    fact2934, fact2935, fact2936, fact2937, fact2938, fact2939, fact2940, fact2941, fact2942,
    fact2943, fact2944, fact2945, fact2946, fact2947, fact2949, fact2948, fact2950, fact2951,
    fact2952, fact2953, fact2954, fact2955, fact2956, fact2957, fact2958, fact2960, fact2961,
    fact2962⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1430 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOne)) = (fun i ↦ (948374913 : Nat).testBit i.val) :=
  Core.mk_realises 948374913 (dec_true fact2932) (dec_false fact2933) (dec_false fact2934)
    (dec_false fact2935) (dec_false fact2936) (dec_false fact2937) (dec_false fact2938) (dec_true
    fact2939) (dec_true fact2940) (dec_false fact2941) (dec_true fact2942) (dec_true fact2943)
    (dec_false fact2944) (dec_false fact2945) (dec_false fact2946) (dec_false fact2947) (dec_true
    fact2949) (dec_true fact2948) (dec_true fact2950) (dec_false fact2951) (dec_false fact2952)
    (dec_false fact2953) (dec_false fact2954) (dec_true fact2955) (dec_false fact2956) (dec_false
    fact2957) (dec_false fact2958) (dec_true fact2960) (dec_true fact2961) (dec_true fact2962)

/-- Existence of the indicated topological profile. -/
theorem existsRow1430 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948374913 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.OmegaOne)), inferInstance, realises1430⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard10
