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
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CofiniteWithDiscreteTail
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CollapsedErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompactCantorBiconnected
public import LeanPool.TopologyByExample.Spaces.CompactUltrafilterSpaces
public import LeanPool.TopologyByExample.Spaces.CompactUncountableStar
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinity
public import LeanPool.TopologyByExample.Spaces.CompleteErdosInfinityProperties
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DispersionDouble
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard02.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1039 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))
    ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge
    (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity)))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))))
    := ⟨fact1290, fact1291, fact1292, fact1293, fact1294, fact1295, fact1296, fact1298, fact1300,
    fact1301, fact1306, fact1317, fact1318, fact1321, fact1327, fact1328, fact1332, fact1331,
    fact1337, fact1338, fact1339, fact1340, fact1341, fact1345, fact1346, fact1347, fact1348,
    fact1351, fact1353, fact1355⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1039 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.ClosedPointWedge (OnePoint ℚ) (TopologyByExample.CollapsedErdosInfinity))) =
    (fun i ↦ (671286273 : Nat).testBit i.val) :=
  Core.mk_realises 671286273 (dec_true fact1290) (dec_false fact1291) (dec_false fact1292)
    (dec_false fact1293) (dec_false fact1294) (dec_false fact1295) (dec_false fact1296) (dec_false
    fact1298) (dec_false fact1300) (dec_false fact1301) (dec_true fact1306) (dec_false fact1317)
    (dec_false fact1318) (dec_false fact1321) (dec_false fact1327) (dec_false fact1328) (dec_true
    fact1332) (dec_true fact1331) (dec_false fact1337) (dec_false fact1338) (dec_false fact1339)
    (dec_false fact1340) (dec_false fact1341) (dec_false fact1345) (dec_false fact1346) (dec_false
    fact1347) (dec_false fact1348) (dec_true fact1351) (dec_false fact1353) (dec_true fact1355)

/-- Existence of the indicated topological profile. -/
theorem existsRow1039 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671286273 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.ClosedPointWedge (OnePoint ℚ)
    (TopologyByExample.CollapsedErdosInfinity))), inferInstance, realises1039⟩
-- 100000000010000000100000000101: wedge(integer-broom, cofinite-nat-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1043 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain))) := ⟨fact1356, fact1357, fact1358, fact1359, fact1360,
    fact1361, fact1362, fact1363, fact1364, fact1365, fact1366, fact1367, fact1368, fact1369,
    fact1370, fact1373, fact1375, fact1376, fact1377, fact1378, fact1380, fact1382, fact1383,
    fact1385, fact1386, fact1387, fact1388, fact1389, fact1390, fact1391⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1043 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.CofiniteNatChain)) = (fun i ↦ (671351809 :
    Nat).testBit i.val) :=
  Core.mk_realises 671351809 (dec_true fact1356) (dec_false fact1357) (dec_false fact1358)
    (dec_false fact1359) (dec_false fact1360) (dec_false fact1361) (dec_false fact1362) (dec_false
    fact1363) (dec_false fact1364) (dec_false fact1365) (dec_true fact1366) (dec_false fact1367)
    (dec_false fact1368) (dec_false fact1369) (dec_false fact1370) (dec_false fact1373) (dec_false
    fact1375) (dec_false fact1376) (dec_true fact1377) (dec_false fact1378) (dec_false fact1380)
    (dec_false fact1382) (dec_false fact1383) (dec_false fact1385) (dec_false fact1386) (dec_false
    fact1387) (dec_false fact1388) (dec_true fact1389) (dec_false fact1390) (dec_true fact1391)

/-- Existence of the indicated topological profile. -/
theorem existsRow1043 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671351809 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.CofiniteNatChain)), inferInstance, realises1043⟩
-- 100000000011100000100000000101: product(cofinite-real-chain, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1049 : (T0Space ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace ((TopologyByExample.CofiniteRealChain)
    × (TopologyByExample.IntegerBroom))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom))) ∧ (¬(CompactSpace
    ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))) ∧
    (ParacompactSpace ((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)))
    := ⟨fact1392, fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1400, fact1401,
    fact1402, fact1403, fact1404, fact1405, fact1406, fact1407, fact1408, fact1409, fact1410,
    fact1411, fact1412, fact1413, fact1414, fact1415, fact1416, fact1417, fact1418, fact1419,
    fact1420, fact1421, fact1422⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1049 : Core.studyRow ((TopologyByExample.CofiniteRealChain) ×
    (TopologyByExample.IntegerBroom)) = (fun i ↦ (671357953 : Nat).testBit i.val) :=
  Core.mk_realises 671357953 (dec_true fact1392) (dec_false fact1394) (dec_false fact1395)
    (dec_false fact1396) (dec_false fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false
    fact1400) (dec_false fact1401) (dec_false fact1402) (dec_true fact1403) (dec_true fact1404)
    (dec_true fact1405) (dec_false fact1406) (dec_false fact1407) (dec_false fact1408) (dec_false
    fact1409) (dec_false fact1410) (dec_true fact1411) (dec_false fact1412) (dec_false fact1413)
    (dec_false fact1414) (dec_false fact1415) (dec_false fact1416) (dec_false fact1417) (dec_false
    fact1418) (dec_false fact1419) (dec_true fact1420) (dec_false fact1421) (dec_true fact1422)

/-- Existence of the indicated topological profile. -/
theorem existsRow1049 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671357953 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteRealChain) × (TopologyByExample.IntegerBroom)), inferInstance,
    realises1049⟩
-- 000000000010010000100000000101: product(cofinite-nat-chain, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1051 : (¬(T0Space ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤))))
    ∧ (¬(T1Space ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology
    Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology
    Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool
    ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CofiniteNatChain) × (WithTopology
    Bool ⊤)))) ∧ (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool
    ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CofiniteNatChain) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤))) := ⟨fact1423, fact1424,
    fact1425, fact1426, fact1427, fact1428, fact1429, fact1430, fact1431, fact1432, fact1433,
    fact1434, fact1435, fact1436, fact1437, fact1438, fact1439, fact1440, fact1441, fact1442,
    fact1443, fact1444, fact1445, fact1446, fact1447, fact1448, fact1449, fact1450, fact1451,
    fact1452⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1051 : Core.studyRow ((TopologyByExample.CofiniteNatChain) × (WithTopology Bool
    ⊤)) = (fun i ↦ (671360000 : Nat).testBit i.val) :=
  Core.mk_realises 671360000 (dec_false fact1423) (dec_false fact1424) (dec_false fact1425)
    (dec_false fact1426) (dec_false fact1427) (dec_false fact1428) (dec_false fact1429) (dec_false
    fact1430) (dec_false fact1431) (dec_false fact1432) (dec_true fact1433) (dec_false fact1434)
    (dec_false fact1435) (dec_true fact1436) (dec_false fact1437) (dec_false fact1438) (dec_false
    fact1439) (dec_false fact1440) (dec_true fact1441) (dec_false fact1442) (dec_false fact1443)
    (dec_false fact1444) (dec_false fact1445) (dec_false fact1446) (dec_false fact1447) (dec_false
    fact1448) (dec_false fact1449) (dec_true fact1450) (dec_false fact1451) (dec_true fact1452)

/-- Existence of the indicated topological profile. -/
theorem existsRow1051 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671360000 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteNatChain) × (WithTopology Bool ⊤)), inferInstance, realises1051⟩
-- 100000000010010000100000000101: wedge(cofinite-naturals, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1052 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine))) := ⟨fact1453, fact1454, fact1455, fact1456, fact1457,
    fact1458, fact1459, fact1460, fact1461, fact1462, fact1463, fact1464, fact1465, fact1466,
    fact1467, fact1468, fact1470, fact1469, fact1471, fact1472, fact1473, fact1474, fact1475,
    fact1476, fact1477, fact1478, fact1479, fact1480, fact1481, fact1482⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1052 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (671360001 : Nat).testBit i.val) :=
  Core.mk_realises 671360001 (dec_true fact1453) (dec_false fact1454) (dec_false fact1455)
    (dec_false fact1456) (dec_false fact1457) (dec_false fact1458) (dec_false fact1459) (dec_false
    fact1460) (dec_false fact1461) (dec_false fact1462) (dec_true fact1463) (dec_false fact1464)
    (dec_false fact1465) (dec_true fact1466) (dec_false fact1467) (dec_false fact1468) (dec_false
    fact1470) (dec_false fact1469) (dec_true fact1471) (dec_false fact1472) (dec_false fact1473)
    (dec_false fact1474) (dec_false fact1475) (dec_false fact1476) (dec_false fact1477) (dec_false
    fact1478) (dec_false fact1479) (dec_true fact1480) (dec_false fact1481) (dec_true fact1482)

/-- Existence of the indicated topological profile. -/
theorem existsRow1052 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671360001 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.KhalimskyLine)),
    inferInstance, realises1052⟩
-- 110000000010010000100000000101: wedge(cofinite-naturals, cofinite-real-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1053 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain))) := ⟨fact1483, fact1484, fact1485, fact1486, fact1487,
    fact1488, fact1489, fact1490, fact1491, fact1492, fact1493, fact1494, fact1495, fact1496,
    fact1497, fact1498, fact1500, fact1501, fact1502, fact1503, fact1504, fact1505, fact1506,
    fact1507, fact1508, fact1509, fact1510, fact1511, fact1512, fact1513⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1053 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.CofiniteRealChain)) = (fun i ↦ (671360003 : Nat).testBit i.val) :=
  Core.mk_realises 671360003 (dec_true fact1483) (dec_true fact1484) (dec_false fact1485)
    (dec_false fact1486) (dec_false fact1487) (dec_false fact1488) (dec_false fact1489) (dec_false
    fact1490) (dec_false fact1491) (dec_false fact1492) (dec_true fact1493) (dec_false fact1494)
    (dec_false fact1495) (dec_true fact1496) (dec_false fact1497) (dec_false fact1498) (dec_false
    fact1500) (dec_false fact1501) (dec_true fact1502) (dec_false fact1503) (dec_false fact1504)
    (dec_false fact1505) (dec_false fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false
    fact1509) (dec_false fact1510) (dec_true fact1511) (dec_false fact1512) (dec_true fact1513)

/-- Existence of the indicated topological profile. -/
theorem existsRow1053 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671360003 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.CofiniteRealChain)),
    inferInstance, realises1053⟩
-- 100000000011111100100000000101: wedge(cofinite-real-chain, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1070 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval))) := ⟨fact1514, fact1515, fact1516, fact1517, fact1518,
    fact1519, fact1520, fact1521, fact1522, fact1523, fact1524, fact1525, fact1526, fact1527,
    fact1528, fact1529, fact1530, fact1531, fact1532, fact1533, fact1534, fact1535, fact1536,
    fact1537, fact1538, fact1539, fact1540, fact1541, fact1542, fact1543⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1070 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (671415297 : Nat).testBit i.val) :=
  Core.mk_realises 671415297 (dec_true fact1514) (dec_false fact1515) (dec_false fact1516)
    (dec_false fact1517) (dec_false fact1518) (dec_false fact1519) (dec_false fact1520) (dec_false
    fact1521) (dec_false fact1522) (dec_false fact1523) (dec_true fact1524) (dec_true fact1525)
    (dec_true fact1526) (dec_true fact1527) (dec_true fact1528) (dec_true fact1529) (dec_false
    fact1530) (dec_false fact1531) (dec_true fact1532) (dec_false fact1533) (dec_false fact1534)
    (dec_false fact1535) (dec_false fact1536) (dec_false fact1537) (dec_false fact1538) (dec_false
    fact1539) (dec_false fact1540) (dec_true fact1541) (dec_false fact1542) (dec_true fact1543)

/-- Existence of the indicated topological profile. -/
theorem existsRow1070 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671415297 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1070⟩
-- 110000000011111100100000000101: cofinite-real-chain

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1071 : (T0Space TopologyByExample.CofiniteRealChain) ∧ (T1Space
    TopologyByExample.CofiniteRealChain) ∧ (¬(T2Space TopologyByExample.CofiniteRealChain)) ∧
    (¬(T25Space TopologyByExample.CofiniteRealChain)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CofiniteRealChain)) ∧
    (¬(RegularSpace TopologyByExample.CofiniteRealChain)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(NormalSpace TopologyByExample.CofiniteRealChain)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.CofiniteRealChain)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CofiniteRealChain)) ∧ (PreconnectedSpace TopologyByExample.CofiniteRealChain)
    ∧ (TopologyByExample.PathPreconnectedSpace TopologyByExample.CofiniteRealChain) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.CofiniteRealChain) ∧
    (LocallyConnectedSpace TopologyByExample.CofiniteRealChain) ∧ (LocallyPathConnectedSpace
    TopologyByExample.CofiniteRealChain) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CofiniteRealChain) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CofiniteRealChain)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CofiniteRealChain) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(DiscreteTopology
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CofiniteRealChain)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CofiniteRealChain)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CofiniteRealChain) ∧ (¬(CompactSpace TopologyByExample.CofiniteRealChain)) ∧
    (ParacompactSpace TopologyByExample.CofiniteRealChain) := ⟨Shared03.fact79, Shared03.fact48,
    Shared03.fact52, Shared03.fact83, Shared03.fact65, Shared03.fact77, Shared03.fact57,
    Shared03.fact51, Shared03.fact55, Shared03.fact76, Shared03.fact58, Shared03.fact68,
    Shared03.fact43, Shared03.fact75, Shared03.fact74, Shared03.fact73, fact1544, Shared03.fact72,
    Shared03.fact46, Shared03.fact81, Shared03.fact80, Shared03.fact82, Shared03.fact61,
    Shared03.fact78, Shared03.fact62, Shared03.fact53, Shared03.fact54, Shared03.fact59,
    Shared03.fact44, Shared03.fact45⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1071 : Core.studyRow (TopologyByExample.CofiniteRealChain) = (fun i ↦ (671415299 :
    Nat).testBit i.val) :=
  Core.mk_realises 671415299 (dec_true Shared03.fact79) (dec_true Shared03.fact48) (dec_false
    Shared03.fact52) (dec_false Shared03.fact83) (dec_false Shared03.fact65) (dec_false
    Shared03.fact77) (dec_false Shared03.fact57) (dec_false Shared03.fact51) (dec_false
    Shared03.fact55) (dec_false Shared03.fact76) (dec_true Shared03.fact58) (dec_true
    Shared03.fact68) (dec_true Shared03.fact43) (dec_true Shared03.fact75) (dec_true
    Shared03.fact74) (dec_true Shared03.fact73) (dec_false fact1544) (dec_false Shared03.fact72)
    (dec_true Shared03.fact46) (dec_false Shared03.fact81) (dec_false Shared03.fact80) (dec_false
    Shared03.fact82) (dec_false Shared03.fact61) (dec_false Shared03.fact78) (dec_false
    Shared03.fact62) (dec_false Shared03.fact53) (dec_false Shared03.fact54) (dec_true
    Shared03.fact59) (dec_false Shared03.fact44) (dec_true Shared03.fact45)

/-- Existence of the indicated topological profile. -/
theorem existsRow1071 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671415299 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CofiniteRealChain), inferInstance, realises1071⟩
-- 111111111100000000010000000101: product(collapsed-erdos-dispersion-space, discrete-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1076 : (T0Space ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (T1Space
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (T2Space
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (T25Space
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ))) ∧ (RegularSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (NormalSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CollapsedErdosInfinity) ×
    (ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) ∧ (¬(CompactSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)))) ∧ (ParacompactSpace
    ((TopologyByExample.CollapsedErdosInfinity) × (ℕ))) := ⟨fact1545, fact1546, fact1554, fact1557,
    fact1558, fact1560, fact1561, fact1563, fact1564, fact1565, fact1566, fact1567, fact1568,
    fact1569, fact1570, fact1571, fact1573, fact1574, fact1575, fact1576, fact1578, fact1580,
    fact1584, fact1585, fact1586, fact1587, fact1589, fact1591, fact1592, fact1593⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1076 : Core.studyRow ((TopologyByExample.CollapsedErdosInfinity) × (ℕ)) = (fun i ↦
    (671613951 : Nat).testBit i.val) :=
  Core.mk_realises 671613951 (dec_true fact1545) (dec_true fact1546) (dec_true fact1554) (dec_true
    fact1557) (dec_true fact1558) (dec_true fact1560) (dec_true fact1561) (dec_true fact1563)
    (dec_true fact1564) (dec_true fact1565) (dec_false fact1566) (dec_false fact1567) (dec_false
    fact1568) (dec_false fact1569) (dec_false fact1570) (dec_false fact1571) (dec_false fact1573)
    (dec_false fact1574) (dec_false fact1575) (dec_true fact1576) (dec_false fact1578) (dec_false
    fact1580) (dec_false fact1584) (dec_false fact1585) (dec_false fact1586) (dec_false fact1587)
    (dec_false fact1589) (dec_true fact1591) (dec_false fact1592) (dec_true fact1593)

/-- Existence of the indicated topological profile. -/
theorem existsRow1076 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671613951 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CollapsedErdosInfinity) × (ℕ)), inferInstance, realises1076⟩
-- 111111111110000000010000000101: wedge(collapsed-erdos-dispersion-space, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1080 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact1594, fact1595, fact1596, fact1597,
    fact1598, fact1599, fact1600, fact1601, fact1602, fact1603, fact1604, fact1605, fact1607,
    fact1608, fact1609, fact1611, fact1613, fact1614, fact1615, fact1616, fact1617, fact1618,
    fact1619, fact1620, fact1621, fact1622, fact1623, fact1624, fact1625, fact1626⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1080 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CollapsedErdosInfinity) (TopologyByExample.PseudoArcConstruction.Space)) =
    (fun i ↦ (671614975 : Nat).testBit i.val) :=
  Core.mk_realises 671614975 (dec_true fact1594) (dec_true fact1595) (dec_true fact1596) (dec_true
    fact1597) (dec_true fact1598) (dec_true fact1599) (dec_true fact1600) (dec_true fact1601)
    (dec_true fact1602) (dec_true fact1603) (dec_true fact1604) (dec_false fact1605) (dec_false
    fact1607) (dec_false fact1608) (dec_false fact1609) (dec_false fact1611) (dec_false fact1613)
    (dec_false fact1614) (dec_false fact1615) (dec_true fact1616) (dec_false fact1617) (dec_false
    fact1618) (dec_false fact1619) (dec_false fact1620) (dec_false fact1621) (dec_false fact1622)
    (dec_false fact1623) (dec_true fact1624) (dec_false fact1625) (dec_true fact1626)

/-- Existence of the indicated topological profile. -/
theorem existsRow1080 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671614975 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CollapsedErdosInfinity)
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1080⟩
-- 110000000000010000010000000101: sum(cofinite-nat-chain, cofinite-nat-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1081 : (T0Space ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain))) ∧ (T1Space ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(T2Space ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(T25Space ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(RegularSpace ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(NormalSpace ((TopologyByExample.CofiniteNatChain)
    ⊕ (TopologyByExample.CofiniteNatChain)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain))) ∧ (¬(CompactSpace ((TopologyByExample.CofiniteNatChain)
    ⊕ (TopologyByExample.CofiniteNatChain)))) ∧ (ParacompactSpace
    ((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain))) := ⟨fact1627,
    fact1628, fact1629, fact1630, fact1631, fact1632, fact1633, fact1634, fact1635, fact1636,
    fact1637, fact1638, fact1639, fact1640, fact1641, fact1642, fact1643, fact1644, fact1645,
    fact1646, fact1647, fact1648, fact1649, fact1650, fact1651, fact1652, fact1653, fact1654,
    fact1655, fact1656⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1081 : Core.studyRow ((TopologyByExample.CofiniteNatChain) ⊕
    (TopologyByExample.CofiniteNatChain)) = (fun i ↦ (671621123 : Nat).testBit i.val) :=
  Core.mk_realises 671621123 (dec_true fact1627) (dec_true fact1628) (dec_false fact1629)
    (dec_false fact1630) (dec_false fact1631) (dec_false fact1632) (dec_false fact1633) (dec_false
    fact1634) (dec_false fact1635) (dec_false fact1636) (dec_false fact1637) (dec_false fact1638)
    (dec_false fact1639) (dec_true fact1640) (dec_false fact1641) (dec_false fact1642) (dec_false
    fact1643) (dec_false fact1644) (dec_false fact1645) (dec_true fact1646) (dec_false fact1647)
    (dec_false fact1648) (dec_false fact1649) (dec_false fact1650) (dec_false fact1651) (dec_false
    fact1652) (dec_false fact1653) (dec_true fact1654) (dec_false fact1655) (dec_true fact1656)

/-- Existence of the indicated topological profile. -/
theorem existsRow1081 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671621123 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CofiniteNatChain) ⊕ (TopologyByExample.CofiniteNatChain)), inferInstance,
    realises1081⟩
-- 111111111100010000010000000101: sum(collapsed-bernstein-set, collapsed-bernstein-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1084 : (T0Space ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (T1Space
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (T2Space ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (T25Space
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (RegularSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (NormalSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (CompletelyNormalSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    ∧ (¬(CompactSpace ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)))) ∧ (ParacompactSpace
    ((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)))
    := ⟨fact1659, fact1660, fact1669, fact1672, fact1673, fact1675, fact1676, fact1677, fact1678,
    fact1679, fact1681, fact1682, fact1683, fact1685, fact1690, fact1692, fact1693, fact1694,
    fact1695, fact1696, fact1699, fact1701, fact1705, fact1707, fact1708, fact1709, fact1711,
    fact1714, fact1715, fact1717⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1084 : Core.studyRow ((TopologyByExample.CollapsedBernstein.Space) ⊕
    (TopologyByExample.CollapsedBernstein.Space)) = (fun i ↦ (671622143 : Nat).testBit i.val) :=
  Core.mk_realises 671622143 (dec_true fact1659) (dec_true fact1660) (dec_true fact1669) (dec_true
    fact1672) (dec_true fact1673) (dec_true fact1675) (dec_true fact1676) (dec_true fact1677)
    (dec_true fact1678) (dec_true fact1679) (dec_false fact1681) (dec_false fact1682) (dec_false
    fact1683) (dec_true fact1685) (dec_false fact1690) (dec_false fact1692) (dec_false fact1693)
    (dec_false fact1694) (dec_false fact1695) (dec_true fact1696) (dec_false fact1699) (dec_false
    fact1701) (dec_false fact1705) (dec_false fact1707) (dec_false fact1708) (dec_false fact1709)
    (dec_false fact1711) (dec_true fact1714) (dec_false fact1715) (dec_true fact1717)

/-- Existence of the indicated topological profile. -/
theorem existsRow1084 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671622143 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CollapsedBernstein.Space) ⊕ (TopologyByExample.CollapsedBernstein.Space)),
    inferInstance, realises1084⟩
-- 110000000010010000010000000101: wedge(bernstein-connected-set, cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1085 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (CofiniteTopology ℕ)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ))) := ⟨fact1718, fact1719,
    fact1720, fact1721, fact1722, fact1723, fact1724, fact1725, fact1726, fact1727, fact1728,
    fact1729, fact1730, fact1731, fact1732, fact1733, fact1735, fact1736, fact1734, fact1737,
    fact1738, fact1739, fact1740, fact1741, fact1742, fact1743, fact1744, fact1745, fact1746,
    fact1747⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1085 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology ℕ)) = (fun i ↦ (671622147 :
    Nat).testBit i.val) :=
  Core.mk_realises 671622147 (dec_true fact1718) (dec_true fact1719) (dec_false fact1720)
    (dec_false fact1721) (dec_false fact1722) (dec_false fact1723) (dec_false fact1724) (dec_false
    fact1725) (dec_false fact1726) (dec_false fact1727) (dec_true fact1728) (dec_false fact1729)
    (dec_false fact1730) (dec_true fact1731) (dec_false fact1732) (dec_false fact1733) (dec_false
    fact1735) (dec_false fact1736) (dec_false fact1734) (dec_true fact1737) (dec_false fact1738)
    (dec_false fact1739) (dec_false fact1740) (dec_false fact1741) (dec_false fact1742) (dec_false
    fact1743) (dec_false fact1744) (dec_true fact1745) (dec_false fact1746) (dec_true fact1747)

/-- Existence of the indicated topological profile. -/
theorem existsRow1085 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671622147 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier) (CofiniteTopology
    ℕ)), inferInstance, realises1085⟩
-- 111111111110010000010000000101: collapsed-bernstein-set

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1088 : (T0Space TopologyByExample.CollapsedBernstein.Space) ∧ (T1Space
    TopologyByExample.CollapsedBernstein.Space) ∧ (T2Space
    TopologyByExample.CollapsedBernstein.Space) ∧ (T25Space
    TopologyByExample.CollapsedBernstein.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (RegularSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (CompletelyRegularSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (NormalSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (CompletelyNormalSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (PerfectlyNormalSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (PreconnectedSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (LocallyConnectedSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CollapsedBernstein.Space) ∧ (¬(CompactSpace
    TopologyByExample.CollapsedBernstein.Space)) ∧ (ParacompactSpace
    TopologyByExample.CollapsedBernstein.Space) := ⟨fact1658, fact1657, fact1668, fact1671,
    fact1670, fact1674, fact1665, fact1663, fact1662, fact1661, fact1697, fact1749, fact1750,
    fact1684, fact1689, fact1691, fact1753, fact1754, fact1757, fact1686, fact1698, fact1700,
    fact1704, fact1706, fact1688, fact1687, fact1710, fact1713, fact1702, fact1716⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1088 : Core.studyRow (TopologyByExample.CollapsedBernstein.Space) = (fun i ↦
    (671623167 : Nat).testBit i.val) :=
  Core.mk_realises 671623167 (dec_true fact1658) (dec_true fact1657) (dec_true fact1668) (dec_true
    fact1671) (dec_true fact1670) (dec_true fact1674) (dec_true fact1665) (dec_true fact1663)
    (dec_true fact1662) (dec_true fact1661) (dec_true fact1697) (dec_false fact1749) (dec_false
    fact1750) (dec_true fact1684) (dec_false fact1689) (dec_false fact1691) (dec_false fact1753)
    (dec_false fact1754) (dec_false fact1757) (dec_true fact1686) (dec_false fact1698) (dec_false
    fact1700) (dec_false fact1704) (dec_false fact1706) (dec_false fact1688) (dec_false fact1687)
    (dec_false fact1710) (dec_true fact1713) (dec_false fact1702) (dec_true fact1716)

/-- Existence of the indicated topological profile. -/
theorem existsRow1088 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671623167 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CollapsedBernstein.Space), inferInstance, realises1088⟩
-- 111111111110000011010000000101: collapsed-erdos-dispersion-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1096 : (T0Space TopologyByExample.CollapsedErdosInfinity) ∧ (T1Space
    TopologyByExample.CollapsedErdosInfinity) ∧ (T2Space TopologyByExample.CollapsedErdosInfinity)
    ∧ (T25Space TopologyByExample.CollapsedErdosInfinity) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CollapsedErdosInfinity) ∧
    (RegularSpace TopologyByExample.CollapsedErdosInfinity) ∧ (CompletelyRegularSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (NormalSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (CompletelyNormalSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (PerfectlyNormalSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (PreconnectedSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.CollapsedErdosInfinity) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(DiscreteTopology
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CollapsedErdosInfinity) ∧ (¬(CompactSpace
    TopologyByExample.CollapsedErdosInfinity)) ∧ (ParacompactSpace
    TopologyByExample.CollapsedErdosInfinity) := ⟨fact1288, fact1285, fact1553, fact1556, fact1555,
    fact1559, fact1548, fact1334, fact1333, fact1307, fact1304, fact1315, fact1606, fact1319,
    fact1325, fact1610, fact1303, fact1302, fact1335, fact1322, fact1577, fact1579, fact1583,
    fact1343, fact1324, fact1323, fact1588, fact1349, fact1313, fact1342⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1096 : Core.studyRow (TopologyByExample.CollapsedErdosInfinity) = (fun i ↦
    (671811583 : Nat).testBit i.val) :=
  Core.mk_realises 671811583 (dec_true fact1288) (dec_true fact1285) (dec_true fact1553) (dec_true
    fact1556) (dec_true fact1555) (dec_true fact1559) (dec_true fact1548) (dec_true fact1334)
    (dec_true fact1333) (dec_true fact1307) (dec_true fact1304) (dec_false fact1315) (dec_false
    fact1606) (dec_false fact1319) (dec_false fact1325) (dec_false fact1610) (dec_true fact1303)
    (dec_true fact1302) (dec_false fact1335) (dec_true fact1322) (dec_false fact1577) (dec_false
    fact1579) (dec_false fact1583) (dec_false fact1343) (dec_false fact1324) (dec_false fact1323)
    (dec_false fact1588) (dec_true fact1349) (dec_false fact1313) (dec_true fact1342)

/-- Existence of the indicated topological profile. -/
theorem existsRow1096 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671811583 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CollapsedErdosInfinity), inferInstance, realises1096⟩
-- 110000000010010000110000000101: cofinite-nat-chain

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1098 : (T0Space TopologyByExample.CofiniteNatChain) ∧ (T1Space
    TopologyByExample.CofiniteNatChain) ∧ (¬(T2Space TopologyByExample.CofiniteNatChain)) ∧
    (¬(T25Space TopologyByExample.CofiniteNatChain)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CofiniteNatChain)) ∧
    (¬(RegularSpace TopologyByExample.CofiniteNatChain)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(NormalSpace TopologyByExample.CofiniteNatChain)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.CofiniteNatChain)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CofiniteNatChain)) ∧ (PreconnectedSpace TopologyByExample.CofiniteNatChain) ∧
    (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.CofiniteNatChain)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.CofiniteNatChain)) ∧
    (LocallyConnectedSpace TopologyByExample.CofiniteNatChain) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CofiniteNatChain)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CofiniteNatChain) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CofiniteNatChain) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CofiniteNatChain)) ∧ (¬(DiscreteTopology TopologyByExample.CofiniteNatChain))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.CofiniteNatChain)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.CofiniteNatChain)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.CofiniteNatChain) ∧
    (¬(CompactSpace TopologyByExample.CofiniteNatChain)) ∧ (ParacompactSpace
    TopologyByExample.CofiniteNatChain) := ⟨fact859, fact697, fact862, fact864, fact866, fact716,
    fact719, fact709, fact721, fact723, fact725, fact729, fact731, fact733, fact735, fact1372,
    fact1759, fact1760, fact704, fact696, fact1379, fact1381, fact882, fact1384, fact883, fact874,
    fact884, fact749, fact706, fact702⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1098 : Core.studyRow (TopologyByExample.CofiniteNatChain) = (fun i ↦ (671884291 :
    Nat).testBit i.val) :=
  Core.mk_realises 671884291 (dec_true fact859) (dec_true fact697) (dec_false fact862) (dec_false
    fact864) (dec_false fact866) (dec_false fact716) (dec_false fact719) (dec_false fact709)
    (dec_false fact721) (dec_false fact723) (dec_true fact725) (dec_false fact729) (dec_false
    fact731) (dec_true fact733) (dec_false fact735) (dec_false fact1372) (dec_false fact1759)
    (dec_false fact1760) (dec_true fact704) (dec_true fact696) (dec_false fact1379) (dec_false
    fact1381) (dec_false fact882) (dec_false fact1384) (dec_false fact883) (dec_false fact874)
    (dec_false fact884) (dec_true fact749) (dec_false fact706) (dec_true fact702)

/-- Existence of the indicated topological profile. -/
theorem existsRow1098 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671884291 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CofiniteNatChain), inferInstance, realises1098⟩
-- 111111111110000000010000011101: product(complete-erdos-dispersion-space, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1156 : (T0Space ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (T2Space ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (CompletelyNormalSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)))
    ∧ (PreconnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (TopologicalSpace.MetrizableSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(CompactSpace
    ((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space))))
    ∧ (ParacompactSpace ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact1767, fact1772, fact1773, fact1777,
    fact1778, fact1780, fact1785, fact1788, fact1791, fact1790, fact1793, fact1800, fact1801,
    fact1803, fact1809, fact1810, fact1812, fact1813, fact1815, fact1817, fact1819, fact1821,
    fact1823, fact1824, fact1825, fact1789, fact1826, fact1828, fact1829, fact1830⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1156 : Core.studyRow ((TopologyByExample.CompleteErdosInfinity) ×
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (772278271 : Nat).testBit i.val) :=
  Core.mk_realises 772278271 (dec_true fact1767) (dec_true fact1772) (dec_true fact1773) (dec_true
    fact1777) (dec_true fact1778) (dec_true fact1780) (dec_true fact1785) (dec_true fact1788)
    (dec_true fact1791) (dec_true fact1790) (dec_true fact1793) (dec_false fact1800) (dec_false
    fact1801) (dec_false fact1803) (dec_false fact1809) (dec_false fact1810) (dec_false fact1812)
    (dec_false fact1813) (dec_false fact1815) (dec_true fact1817) (dec_false fact1819) (dec_false
    fact1821) (dec_false fact1823) (dec_false fact1824) (dec_false fact1825) (dec_true fact1789)
    (dec_true fact1826) (dec_true fact1828) (dec_false fact1829) (dec_true fact1830)

/-- Existence of the indicated topological profile. -/
theorem existsRow1156 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (772278271 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompleteErdosInfinity) × (TopologyByExample.PseudoArcConstruction.Space)),
    inferInstance, realises1156⟩
-- 111111111110000011010000011101: complete-erdos-dispersion-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1157 : (T0Space TopologyByExample.CompleteErdosInfinity) ∧ (T1Space
    TopologyByExample.CompleteErdosInfinity) ∧ (T2Space TopologyByExample.CompleteErdosInfinity) ∧
    (T25Space TopologyByExample.CompleteErdosInfinity) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CompleteErdosInfinity) ∧
    (RegularSpace TopologyByExample.CompleteErdosInfinity) ∧ (CompletelyRegularSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (NormalSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (CompletelyNormalSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (PerfectlyNormalSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (PreconnectedSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.CompleteErdosInfinity) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompleteErdosInfinity)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompleteErdosInfinity) ∧ (¬(CompactSpace
    TopologyByExample.CompleteErdosInfinity)) ∧ (ParacompactSpace
    TopologyByExample.CompleteErdosInfinity) := ⟨fact1766, fact1771, fact1770, fact1776, fact1775,
    fact1779, fact1784, fact1782, fact1831, fact1786, fact1792, fact1797, fact1832, fact1802,
    fact1808, fact1807, fact1762, fact1761, fact1814, fact1816, fact1818, fact1820, fact1822,
    fact1805, fact1806, fact1769, fact1768, fact1827, fact1764, fact1781⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1157 : Core.studyRow (TopologyByExample.CompleteErdosInfinity) = (fun i ↦
    (772474879 : Nat).testBit i.val) :=
  Core.mk_realises 772474879 (dec_true fact1766) (dec_true fact1771) (dec_true fact1770) (dec_true
    fact1776) (dec_true fact1775) (dec_true fact1779) (dec_true fact1784) (dec_true fact1782)
    (dec_true fact1831) (dec_true fact1786) (dec_true fact1792) (dec_false fact1797) (dec_false
    fact1832) (dec_false fact1802) (dec_false fact1808) (dec_false fact1807) (dec_true fact1762)
    (dec_true fact1761) (dec_false fact1814) (dec_true fact1816) (dec_false fact1818) (dec_false
    fact1820) (dec_false fact1822) (dec_false fact1805) (dec_false fact1806) (dec_true fact1769)
    (dec_true fact1768) (dec_true fact1827) (dec_false fact1764) (dec_true fact1781)

/-- Existence of the indicated topological profile. -/
theorem existsRow1157 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (772474879 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompleteErdosInfinity), inferInstance, realises1157⟩
-- 111111111100000000011100011101: complete-erdos-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1159 : (T0Space TopologyByExample.CompleteErdos) ∧ (T1Space
    TopologyByExample.CompleteErdos) ∧ (T2Space TopologyByExample.CompleteErdos) ∧ (T25Space
    TopologyByExample.CompleteErdos) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompleteErdos) ∧ (RegularSpace TopologyByExample.CompleteErdos) ∧
    (CompletelyRegularSpace TopologyByExample.CompleteErdos) ∧ (NormalSpace
    TopologyByExample.CompleteErdos) ∧ (CompletelyNormalSpace TopologyByExample.CompleteErdos) ∧
    (PerfectlyNormalSpace TopologyByExample.CompleteErdos) ∧ (¬(PreconnectedSpace
    TopologyByExample.CompleteErdos)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompleteErdos)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompleteErdos)) ∧ (¬(LocallyConnectedSpace TopologyByExample.CompleteErdos))
    ∧ (¬(LocallyPathConnectedSpace TopologyByExample.CompleteErdos)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.CompleteErdos)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.CompleteErdos)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.CompleteErdos)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.CompleteErdos)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.CompleteErdos) ∧
    (TotallyDisconnectedSpace TopologyByExample.CompleteErdos) ∧ (TotallySeparatedSpace
    TopologyByExample.CompleteErdos) ∧ (¬(ZeroDimensionalSpace TopologyByExample.CompleteErdos)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.CompleteErdos)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompleteErdos)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.CompleteErdos) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompleteErdos) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompleteErdos) ∧ (¬(CompactSpace TopologyByExample.CompleteErdos)) ∧
    (ParacompactSpace TopologyByExample.CompleteErdos) := ⟨Shared02.fact239, Shared02.fact219,
    Shared02.fact217, Shared02.fact241, Shared02.fact228, Shared02.fact234, Shared02.fact221,
    Shared02.fact218, Shared02.fact214, Shared02.fact213, Shared02.fact225, Shared02.fact233,
    fact1833, Shared02.fact230, Shared02.fact231, Shared02.fact232, fact1834, fact1835,
    Shared02.fact238, Shared02.fact240, Shared02.fact222, Shared02.fact216, Shared02.fact223,
    Shared02.fact235, Shared02.fact224, Shared02.fact212, Shared02.fact211, Shared02.fact227,
    Shared02.fact210, Shared02.fact215⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1159 : Core.studyRow (TopologyByExample.CompleteErdos) = (fun i ↦ (775422975 :
    Nat).testBit i.val) :=
  Core.mk_realises 775422975 (dec_true Shared02.fact239) (dec_true Shared02.fact219) (dec_true
    Shared02.fact217) (dec_true Shared02.fact241) (dec_true Shared02.fact228) (dec_true
    Shared02.fact234) (dec_true Shared02.fact221) (dec_true Shared02.fact218) (dec_true
    Shared02.fact214) (dec_true Shared02.fact213) (dec_false Shared02.fact225) (dec_false
    Shared02.fact233) (dec_false fact1833) (dec_false Shared02.fact230) (dec_false
    Shared02.fact231) (dec_false Shared02.fact232) (dec_false fact1834) (dec_false fact1835)
    (dec_false Shared02.fact238) (dec_true Shared02.fact240) (dec_true Shared02.fact222) (dec_true
    Shared02.fact216) (dec_false Shared02.fact223) (dec_false Shared02.fact235) (dec_false
    Shared02.fact224) (dec_true Shared02.fact212) (dec_true Shared02.fact211) (dec_true
    Shared02.fact227) (dec_false Shared02.fact210) (dec_true Shared02.fact215)

/-- Existence of the indicated topological profile. -/
theorem existsRow1159 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (775422975 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompleteErdos), inferInstance, realises1159⟩
-- 100000000010000000000000000111: product(cofinite-naturals, uniform-cone(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1177 : (T0Space ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T1Space ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(T25Space ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(RegularSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧ (¬(ZeroDimensionalSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧ (CompactSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom)))) ∧
    (ParacompactSpace ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom)))) := ⟨fact1836, fact1838, fact1839, fact1840, fact1841,
    fact1842, fact1843, fact1844, fact1845, fact1846, fact1847, fact1848, fact1849, fact1850,
    fact1851, fact1852, fact1853, fact1854, fact1855, fact1856, fact1857, fact1858, fact1859,
    fact1860, fact1861, fact1862, fact1863, fact1864, fact1865, fact1866⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1177 : Core.studyRow ((CofiniteTopology ℕ) × (TopologyByExample.UniformCone
    (TopologyByExample.IntegerBroom))) = (fun i ↦ (939525121 : Nat).testBit i.val) :=
  Core.mk_realises 939525121 (dec_true fact1836) (dec_false fact1838) (dec_false fact1839)
    (dec_false fact1840) (dec_false fact1841) (dec_false fact1842) (dec_false fact1843) (dec_false
    fact1844) (dec_false fact1845) (dec_false fact1846) (dec_true fact1847) (dec_false fact1848)
    (dec_false fact1849) (dec_false fact1850) (dec_false fact1851) (dec_false fact1852) (dec_false
    fact1853) (dec_false fact1854) (dec_false fact1855) (dec_false fact1856) (dec_false fact1857)
    (dec_false fact1858) (dec_false fact1859) (dec_false fact1860) (dec_false fact1861) (dec_false
    fact1862) (dec_false fact1863) (dec_true fact1864) (dec_true fact1865) (dec_true fact1866)

/-- Existence of the indicated topological profile. -/
theorem existsRow1177 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525121 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) × (TopologyByExample.UniformCone (TopologyByExample.IntegerBroom))),
    inferInstance, realises1177⟩
-- 110000000010000000000000000111: wedge(cofinite-naturals, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1178 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle))) := ⟨fact1867, fact1868, fact1869, fact1870, fact1871,
    fact1872, fact1873, fact1874, fact1875, fact1876, fact1877, fact1878, fact1879, fact1880,
    fact1881, fact1882, fact1884, fact1885, fact1886, fact1883, fact1887, fact1888, fact1889,
    fact1890, fact1891, fact1892, fact1893, fact1894, fact1895, fact1896⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1178 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939525123 : Nat).testBit i.val) :=
  Core.mk_realises 939525123 (dec_true fact1867) (dec_true fact1868) (dec_false fact1869)
    (dec_false fact1870) (dec_false fact1871) (dec_false fact1872) (dec_false fact1873) (dec_false
    fact1874) (dec_false fact1875) (dec_false fact1876) (dec_true fact1877) (dec_false fact1878)
    (dec_false fact1879) (dec_false fact1880) (dec_false fact1881) (dec_false fact1882) (dec_false
    fact1884) (dec_false fact1885) (dec_false fact1886) (dec_false fact1883) (dec_false fact1887)
    (dec_false fact1888) (dec_false fact1889) (dec_false fact1890) (dec_false fact1891) (dec_false
    fact1892) (dec_false fact1893) (dec_true fact1894) (dec_true fact1895) (dec_true fact1896)

/-- Existence of the indicated topological profile. -/
theorem existsRow1178 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525123 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.WarsawCircle)),
    inferInstance, realises1178⟩
-- 000000000000010000000000000111: sum(cofinite-naturals, indiscrete-loop-blowup(cofinite-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1212 : (¬(T0Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))))) ∧ (¬(T1Space ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (¬(T2Space
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(T25Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology
    ℕ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (¬(RegularSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (¬(CompletelyNormalSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))))) ∧ (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (LocallyConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧ (¬(DiscreteTopology
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧ (CompactSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (ParacompactSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) := ⟨fact1898, fact1900, fact1901, fact1902, fact1903, fact1904,
    fact1905, fact1906, fact1907, fact1908, fact1910, fact1911, fact1912, fact1914, fact1915,
    fact1916, fact1917, fact1918, fact1919, fact1921, fact1922, fact1923, fact1924, fact1925,
    fact1926, fact1927, fact1928, fact1930, fact1932, fact1934⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1212 : Core.studyRow ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))) = (fun i ↦ (939532288 :
    Nat).testBit i.val) :=
  Core.mk_realises 939532288 (dec_false fact1898) (dec_false fact1900) (dec_false fact1901)
    (dec_false fact1902) (dec_false fact1903) (dec_false fact1904) (dec_false fact1905) (dec_false
    fact1906) (dec_false fact1907) (dec_false fact1908) (dec_false fact1910) (dec_false fact1911)
    (dec_false fact1912) (dec_true fact1914) (dec_false fact1915) (dec_false fact1916) (dec_false
    fact1917) (dec_false fact1918) (dec_false fact1919) (dec_false fact1921) (dec_false fact1922)
    (dec_false fact1923) (dec_false fact1924) (dec_false fact1925) (dec_false fact1926) (dec_false
    fact1927) (dec_false fact1928) (dec_true fact1930) (dec_true fact1932) (dec_true fact1934)

/-- Existence of the indicated topological profile. -/
theorem existsRow1212 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532288 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))),
    inferInstance, realises1212⟩
-- 110000000000010000000000000111: sum(cofinite-naturals, uniform-cone(cofinite-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1214 : (T0Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (T1Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(RegularSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(CompletelyNormalSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (LocallyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (¬(LocallyPathConnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology
    ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (CompactSpace ((CofiniteTopology ℕ) ⊕
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (ParacompactSpace ((CofiniteTopology
    ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) := ⟨fact1936, fact1938, fact1939,
    fact1940, fact1941, fact1942, fact1943, fact1944, fact1945, fact1946, fact1948, fact1949,
    fact1950, fact1952, fact1953, fact1954, fact1955, fact1961, fact1962, fact1960, fact1963,
    fact1964, fact1965, fact1966, fact1967, fact1968, fact1969, fact1971, fact1973, fact1975⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1214 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))) = (fun i ↦ (939532291 : Nat).testBit i.val) :=
  Core.mk_realises 939532291 (dec_true fact1936) (dec_true fact1938) (dec_false fact1939)
    (dec_false fact1940) (dec_false fact1941) (dec_false fact1942) (dec_false fact1943) (dec_false
    fact1944) (dec_false fact1945) (dec_false fact1946) (dec_false fact1948) (dec_false fact1949)
    (dec_false fact1950) (dec_true fact1952) (dec_false fact1953) (dec_false fact1954) (dec_false
    fact1955) (dec_false fact1961) (dec_false fact1962) (dec_false fact1960) (dec_false fact1963)
    (dec_false fact1964) (dec_false fact1965) (dec_false fact1966) (dec_false fact1967) (dec_false
    fact1968) (dec_false fact1969) (dec_true fact1971) (dec_true fact1973) (dec_true fact1975)

/-- Existence of the indicated topological profile. -/
theorem existsRow1214 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532291 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (TopologyByExample.UniformCone (CofiniteTopology ℕ))), inferInstance,
    realises1214⟩
-- 000000000010010000000000000111: indiscrete-loop-blowup(cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1223 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology
    ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (CofiniteTopology ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))) := ⟨fact1897, fact1899,
    fact1979, fact1980, fact1981, fact1978, fact1982, fact1983, fact1984, fact1985, fact1986,
    fact1987, fact1988, fact1913, fact1989, fact1990, fact1991, fact1992, fact1993, fact1920,
    fact1994, fact1995, fact1996, fact1997, fact1998, fact1999, fact2000, fact1929, fact1931,
    fact1933⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1223 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ))
    = (fun i ↦ (939533312 : Nat).testBit i.val) :=
  Core.mk_realises 939533312 (dec_false fact1897) (dec_false fact1899) (dec_false fact1979)
    (dec_false fact1980) (dec_false fact1981) (dec_false fact1978) (dec_false fact1982) (dec_false
    fact1983) (dec_false fact1984) (dec_false fact1985) (dec_true fact1986) (dec_false fact1987)
    (dec_false fact1988) (dec_true fact1913) (dec_false fact1989) (dec_false fact1990) (dec_false
    fact1991) (dec_false fact1992) (dec_false fact1993) (dec_false fact1920) (dec_false fact1994)
    (dec_false fact1995) (dec_false fact1996) (dec_false fact1997) (dec_false fact1998) (dec_false
    fact1999) (dec_false fact2000) (dec_true fact1929) (dec_true fact1931) (dec_true fact1933)

/-- Existence of the indicated topological profile. -/
theorem existsRow1223 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533312 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (CofiniteTopology ℕ)), inferInstance, realises1223⟩
-- 110000000010010000000000000111: wedge(cofinite-naturals, uniform-cone(cofinite-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1225 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) := ⟨fact2002, fact2003, fact2004, fact2005, fact2006, fact2007,
    fact2008, fact2009, fact2010, fact2011, fact2013, fact2014, fact2015, fact2016, fact2017,
    fact2018, fact2020, fact2021, fact2023, fact2019, fact2024, fact2025, fact2026, fact2027,
    fact2028, fact2029, fact2030, fact2031, fact2032, fact2033⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1225 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) = (fun i ↦ (939533315 : Nat).testBit
    i.val) :=
  Core.mk_realises 939533315 (dec_true fact2002) (dec_true fact2003) (dec_false fact2004)
    (dec_false fact2005) (dec_false fact2006) (dec_false fact2007) (dec_false fact2008) (dec_false
    fact2009) (dec_false fact2010) (dec_false fact2011) (dec_true fact2013) (dec_false fact2014)
    (dec_false fact2015) (dec_true fact2016) (dec_false fact2017) (dec_false fact2018) (dec_false
    fact2020) (dec_false fact2021) (dec_false fact2023) (dec_false fact2019) (dec_false fact2024)
    (dec_false fact2025) (dec_false fact2026) (dec_false fact2027) (dec_false fact2028) (dec_false
    fact2029) (dec_false fact2030) (dec_true fact2031) (dec_true fact2032) (dec_true fact2033)

/-- Existence of the indicated topological profile. -/
theorem existsRow1225 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533315 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))), inferInstance, realises1225⟩
-- 000000000011010000000000000111: indiscrete-tail-blowup(uniform-cone(cofinite-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1234 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) := ⟨fact2034, fact2035, fact2040, fact2041, fact2042, fact2039,
    fact2044, fact2046, fact2048, fact2050, fact2051, fact2052, fact2053, fact2054, fact2056,
    fact2057, fact2058, fact2059, fact2060, fact2061, fact2062, fact2063, fact2064, fact2065,
    fact2066, fact2067, fact2068, fact2069, fact2070, fact2071⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1234 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) = (fun i ↦ (939535360 : Nat).testBit
    i.val) :=
  Core.mk_realises 939535360 (dec_false fact2034) (dec_false fact2035) (dec_false fact2040)
    (dec_false fact2041) (dec_false fact2042) (dec_false fact2039) (dec_false fact2044) (dec_false
    fact2046) (dec_false fact2048) (dec_false fact2050) (dec_true fact2051) (dec_true fact2052)
    (dec_false fact2053) (dec_true fact2054) (dec_false fact2056) (dec_false fact2057) (dec_false
    fact2058) (dec_false fact2059) (dec_false fact2060) (dec_false fact2061) (dec_false fact2062)
    (dec_false fact2063) (dec_false fact2064) (dec_false fact2065) (dec_false fact2066) (dec_false
    fact2067) (dec_false fact2068) (dec_true fact2069) (dec_true fact2070) (dec_true fact2071)

/-- Existence of the indicated topological profile. -/
theorem existsRow1234 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535360 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))),
    inferInstance, realises1234⟩
-- 000000000011110000000000000111: indiscrete-loop-blowup(uniform-cone(cofinite-naturals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1243 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ)))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))))
    ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) := ⟨fact2072, fact2073, fact2076, fact2077, fact2078, fact2075,
    fact2079, fact2080, fact2081, fact2082, fact2083, fact2084, fact2086, fact2087, fact2088,
    fact2089, fact2090, fact2091, fact2092, fact2093, fact2094, fact2095, fact2096, fact2097,
    fact2098, fact2099, fact2100, fact2101, fact2102, fact2103⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1243 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) = (fun i ↦ (939539456 : Nat).testBit
    i.val) :=
  Core.mk_realises 939539456 (dec_false fact2072) (dec_false fact2073) (dec_false fact2076)
    (dec_false fact2077) (dec_false fact2078) (dec_false fact2075) (dec_false fact2079) (dec_false
    fact2080) (dec_false fact2081) (dec_false fact2082) (dec_true fact2083) (dec_true fact2084)
    (dec_true fact2086) (dec_true fact2087) (dec_false fact2088) (dec_false fact2089) (dec_false
    fact2090) (dec_false fact2091) (dec_false fact2092) (dec_false fact2093) (dec_false fact2094)
    (dec_false fact2095) (dec_false fact2096) (dec_false fact2097) (dec_false fact2098) (dec_false
    fact2099) (dec_false fact2100) (dec_true fact2101) (dec_true fact2102) (dec_true fact2103)

/-- Existence of the indicated topological profile. -/
theorem existsRow1243 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539456 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (CofiniteTopology ℕ))),
    inferInstance, realises1243⟩
-- 110000000011110000000000000111: uniform-cone(cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1245 : (T0Space (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧ (T1Space
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone (CofiniteTopology
    ℕ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(NormalSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone (CofiniteTopology
    ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone (CofiniteTopology
    ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone (CofiniteTopology
    ℕ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (CofiniteTopology ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (CofiniteTopology ℕ))) := ⟨fact1935, fact1937, fact2104,
    fact2105, fact2106, fact2038, fact2043, fact2045, fact2047, fact2049, fact2012, fact1956,
    fact2085, fact1951, fact2055, fact2107, fact1957, fact2108, fact2022, fact1959, fact2111,
    fact2112, fact2113, fact2114, fact2110, fact2109, fact2115, fact1970, fact1972, fact1974⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1245 : Core.studyRow (TopologyByExample.UniformCone (CofiniteTopology ℕ)) = (fun i
    ↦ (939539459 : Nat).testBit i.val) :=
  Core.mk_realises 939539459 (dec_true fact1935) (dec_true fact1937) (dec_false fact2104)
    (dec_false fact2105) (dec_false fact2106) (dec_false fact2038) (dec_false fact2043) (dec_false
    fact2045) (dec_false fact2047) (dec_false fact2049) (dec_true fact2012) (dec_true fact1956)
    (dec_true fact2085) (dec_true fact1951) (dec_false fact2055) (dec_false fact2107) (dec_false
    fact1957) (dec_false fact2108) (dec_false fact2022) (dec_false fact1959) (dec_false fact2111)
    (dec_false fact2112) (dec_false fact2113) (dec_false fact2114) (dec_false fact2110) (dec_false
    fact2109) (dec_false fact2115) (dec_true fact1970) (dec_true fact1972) (dec_true fact1974)

/-- Existence of the indicated topological profile. -/
theorem existsRow1245 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539459 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (CofiniteTopology ℕ)), inferInstance, realises1245⟩
-- 000001111000011000000000000111: sum(indiscrete-pair, compact-uncountable-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1262 : (¬(T0Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (CompletelyRegularSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (NormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (CompletelyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (¬(PerfectlyNormalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(PreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallySeparatedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) ∧ (ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar))) := ⟨fact2116, fact2117,
    fact2118, fact2119, fact2120, fact2121, fact2122, fact2123, fact2124, fact2125, fact2126,
    fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2133, fact2134, fact2135,
    fact2136, fact2137, fact2138, fact2139, fact2140, fact2141, fact2142, fact2143, fact2144,
    fact2145⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1262 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.CompactUncountableStar)) = (fun i ↦ (939549152 : Nat).testBit i.val) :=
  Core.mk_realises 939549152 (dec_false fact2116) (dec_false fact2117) (dec_false fact2118)
    (dec_false fact2119) (dec_false fact2120) (dec_true fact2121) (dec_true fact2122) (dec_true
    fact2123) (dec_true fact2124) (dec_false fact2125) (dec_false fact2126) (dec_false fact2127)
    (dec_false fact2128) (dec_true fact2129) (dec_true fact2130) (dec_false fact2131) (dec_false
    fact2132) (dec_false fact2133) (dec_false fact2134) (dec_false fact2135) (dec_false fact2136)
    (dec_false fact2137) (dec_false fact2138) (dec_false fact2139) (dec_false fact2140) (dec_false
    fact2141) (dec_false fact2142) (dec_true fact2143) (dec_true fact2144) (dec_true fact2145)

/-- Existence of the indicated topological profile. -/
theorem existsRow1262 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939549152 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.CompactUncountableStar)), inferInstance,
    realises1262⟩
-- 000001111011011000000000000111: indiscrete-tail-blowup(compact-uncountable-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1272 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar))) := ⟨fact2146, fact2147, fact2150, fact2151,
    fact2152, fact2153, fact2154, fact2155, fact2156, fact2157, fact2158, fact2148, fact2149,
    fact2159, fact2160, fact2161, fact2162, fact2163, fact2164, fact2165, fact2166, fact2167,
    fact2168, fact2169, fact2170, fact2171, fact2172, fact2173, fact2174, fact2175⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1272 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.CompactUncountableStar)) = (fun i ↦ (939552224 : Nat).testBit i.val) :=
  Core.mk_realises 939552224 (dec_false fact2146) (dec_false fact2147) (dec_false fact2150)
    (dec_false fact2151) (dec_false fact2152) (dec_true fact2153) (dec_true fact2154) (dec_true
    fact2155) (dec_true fact2156) (dec_false fact2157) (dec_true fact2158) (dec_true fact2148)
    (dec_false fact2149) (dec_true fact2159) (dec_true fact2160) (dec_false fact2161) (dec_false
    fact2162) (dec_false fact2163) (dec_false fact2164) (dec_false fact2165) (dec_false fact2166)
    (dec_false fact2167) (dec_false fact2168) (dec_false fact2169) (dec_false fact2170) (dec_false
    fact2171) (dec_false fact2172) (dec_true fact2173) (dec_true fact2174) (dec_true fact2175)

/-- Existence of the indicated topological profile. -/
theorem existsRow1272 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939552224 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.CompactUncountableStar)),
    inferInstance, realises1272⟩
-- 000001111011111000000000000111: indiscrete-loop-blowup(compact-uncountable-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1282 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar))) := ⟨fact890, fact892, fact898, fact900, fact902,
    fact907, fact911, fact915, fact917, fact920, fact2176, fact2177, fact2178, fact927, fact896,
    fact897, fact2179, fact2180, fact2181, fact934, fact936, fact938, fact940, fact942, fact944,
    fact946, fact948, fact953, fact2182, fact957⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1282 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CompactUncountableStar)) = (fun i ↦ (939556320 : Nat).testBit i.val) :=
  Core.mk_realises 939556320 (dec_false fact890) (dec_false fact892) (dec_false fact898) (dec_false
    fact900) (dec_false fact902) (dec_true fact907) (dec_true fact911) (dec_true fact915) (dec_true
    fact917) (dec_false fact920) (dec_true fact2176) (dec_true fact2177) (dec_true fact2178)
    (dec_true fact927) (dec_true fact896) (dec_false fact897) (dec_false fact2179) (dec_false
    fact2180) (dec_false fact2181) (dec_false fact934) (dec_false fact936) (dec_false fact938)
    (dec_false fact940) (dec_false fact942) (dec_false fact944) (dec_false fact946) (dec_false
    fact948) (dec_true fact953) (dec_true fact2182) (dec_true fact957)

/-- Existence of the indicated topological profile. -/
theorem existsRow1282 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939556320 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CompactUncountableStar)),
    inferInstance, realises1282⟩
-- 000000000000011100000000000111: sum(cofinite-reals, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1284 : (¬(T0Space ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T1Space
    ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space ((CofiniteTopology ℝ) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))))
    ∧ (¬(RegularSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(NormalSpace ((CofiniteTopology ℝ) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(PreconnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (CompactSpace ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) ∧ (ParacompactSpace
    ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤))) := ⟨fact2183, fact2184, fact2185, fact2186,
    fact2187, fact2188, fact2189, fact2190, fact2191, fact2192, fact2193, fact2194, fact2195,
    fact2196, fact2197, fact2198, fact2199, fact2200, fact2201, fact2202, fact2203, fact2204,
    fact2205, fact2206, fact2207, fact2208, fact2209, fact2210, fact2211, fact2212⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1284 : Core.studyRow ((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)) = (fun i ↦
    (939581440 : Nat).testBit i.val) :=
  Core.mk_realises 939581440 (dec_false fact2183) (dec_false fact2184) (dec_false fact2185)
    (dec_false fact2186) (dec_false fact2187) (dec_false fact2188) (dec_false fact2189) (dec_false
    fact2190) (dec_false fact2191) (dec_false fact2192) (dec_false fact2193) (dec_false fact2194)
    (dec_false fact2195) (dec_true fact2196) (dec_true fact2197) (dec_true fact2198) (dec_false
    fact2199) (dec_false fact2200) (dec_false fact2201) (dec_false fact2202) (dec_false fact2203)
    (dec_false fact2204) (dec_false fact2205) (dec_false fact2206) (dec_false fact2207) (dec_false
    fact2208) (dec_false fact2209) (dec_true fact2210) (dec_true fact2211) (dec_true fact2212)

/-- Existence of the indicated topological profile. -/
theorem existsRow1284 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581440 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) ⊕ (WithTopology (ℝ) ⊤)), inferInstance, realises1284⟩
-- 110000000000011100000000000111: sum(cofinite-reals, cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1286 : (T0Space ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧ (T1Space
    ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧ (¬(T2Space ((CofiniteTopology ℝ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))))
    ∧ (¬(RegularSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace ((CofiniteTopology ℝ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology
    ℝ)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(PreconnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧
    (LocallyPathConnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology
    ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧
    (CompactSpace ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) ∧ (ParacompactSpace
    ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ))) := ⟨fact2213, fact2214, fact2215, fact2216,
    fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223, fact2224, fact2225,
    fact2226, fact2227, fact2228, fact2229, fact2231, fact2232, fact2230, fact2233, fact2234,
    fact2235, fact2236, fact2237, fact2238, fact2239, fact2240, fact2241, fact2242⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1286 : Core.studyRow ((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)) = (fun i ↦
    (939581443 : Nat).testBit i.val) :=
  Core.mk_realises 939581443 (dec_true fact2213) (dec_true fact2214) (dec_false fact2215)
    (dec_false fact2216) (dec_false fact2217) (dec_false fact2218) (dec_false fact2219) (dec_false
    fact2220) (dec_false fact2221) (dec_false fact2222) (dec_false fact2223) (dec_false fact2224)
    (dec_false fact2225) (dec_true fact2226) (dec_true fact2227) (dec_true fact2228) (dec_false
    fact2229) (dec_false fact2231) (dec_false fact2232) (dec_false fact2230) (dec_false fact2233)
    (dec_false fact2234) (dec_false fact2235) (dec_false fact2236) (dec_false fact2237) (dec_false
    fact2238) (dec_false fact2239) (dec_true fact2240) (dec_true fact2241) (dec_true fact2242)

/-- Existence of the indicated topological profile. -/
theorem existsRow1286 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581443 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) ⊕ (CofiniteTopology ℝ)), inferInstance, realises1286⟩
-- 000001111000011100000000000111: sum(compact-uncountable-star, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1293 : (¬(T0Space ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (RegularSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (NormalSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (CompletelyNormalSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (LocallyConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.CompactUncountableStar)
    ⊕ (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology
    (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤))) ∧ (CompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤))) ∧ (ParacompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤))) := ⟨fact2243, fact2244,
    fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251, fact2252, fact2253,
    fact2254, fact2255, fact2256, fact2257, fact2258, fact2259, fact2260, fact2261, fact2262,
    fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269, fact2270, fact2271,
    fact2272⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1293 : Core.studyRow ((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology
    (ℝ) ⊤)) = (fun i ↦ (939581920 : Nat).testBit i.val) :=
  Core.mk_realises 939581920 (dec_false fact2243) (dec_false fact2244) (dec_false fact2245)
    (dec_false fact2246) (dec_false fact2247) (dec_true fact2248) (dec_true fact2249) (dec_true
    fact2250) (dec_true fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false fact2254)
    (dec_false fact2255) (dec_true fact2256) (dec_true fact2257) (dec_true fact2258) (dec_false
    fact2259) (dec_false fact2260) (dec_false fact2261) (dec_false fact2262) (dec_false fact2263)
    (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_false fact2267) (dec_false
    fact2268) (dec_false fact2269) (dec_true fact2270) (dec_true fact2271) (dec_true fact2272)

/-- Existence of the indicated topological profile. -/
theorem existsRow1293 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581920 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompactUncountableStar) ⊕ (WithTopology (ℝ) ⊤)), inferInstance, realises1293⟩
-- 111111111000011100000000000111: sum(compact-uncountable-star, compact-uncountable-star)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1294 : (T0Space ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (T1Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (T2Space ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (T25Space
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (RegularSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyRegularSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (NormalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (CompletelyNormalSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) ∧ (CompactSpace
    ((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar))) ∧
    (ParacompactSpace ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar))) := ⟨fact2273, fact2274, fact2275, fact2276,
    fact2277, fact2278, fact2279, fact2280, fact2281, fact2282, fact2283, fact2284, fact2285,
    fact2286, fact2287, fact2288, fact2289, fact2291, fact2292, fact2290, fact2293, fact2294,
    fact2295, fact2296, fact2297, fact2298, fact2299, fact2300, fact2301, fact2302⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1294 : Core.studyRow ((TopologyByExample.CompactUncountableStar) ⊕
    (TopologyByExample.CompactUncountableStar)) = (fun i ↦ (939581951 : Nat).testBit i.val) :=
  Core.mk_realises 939581951 (dec_true fact2273) (dec_true fact2274) (dec_true fact2275) (dec_true
    fact2276) (dec_true fact2277) (dec_true fact2278) (dec_true fact2279) (dec_true fact2280)
    (dec_true fact2281) (dec_false fact2282) (dec_false fact2283) (dec_false fact2284) (dec_false
    fact2285) (dec_true fact2286) (dec_true fact2287) (dec_true fact2288) (dec_false fact2289)
    (dec_false fact2291) (dec_false fact2292) (dec_false fact2290) (dec_false fact2293) (dec_false
    fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false fact2297) (dec_false fact2298)
    (dec_false fact2299) (dec_true fact2300) (dec_true fact2301) (dec_true fact2302)

/-- Existence of the indicated topological profile. -/
theorem existsRow1294 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581951 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompactUncountableStar) ⊕ (TopologyByExample.CompactUncountableStar)),
    inferInstance, realises1294⟩
-- 000001111011111100000000000111: product(compact-uncountable-star, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1308 : (¬(T0Space ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (NormalSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (PreconnectedSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompactUncountableStar) ×
    (WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))) ∧ (CompactSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    ((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤))) := ⟨fact2303, fact2304,
    fact2305, fact2306, fact2307, fact2308, fact2309, fact2310, fact2311, fact2312, fact2313,
    fact2314, fact2315, fact2316, fact2317, fact2318, fact2320, fact2321, fact2322, fact2323,
    fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332,
    fact2333⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1308 : Core.studyRow ((TopologyByExample.CompactUncountableStar) × (WithTopology
    Bool ⊤)) = (fun i ↦ (939589088 : Nat).testBit i.val) :=
  Core.mk_realises 939589088 (dec_false fact2303) (dec_false fact2304) (dec_false fact2305)
    (dec_false fact2306) (dec_false fact2307) (dec_true fact2308) (dec_true fact2309) (dec_true
    fact2310) (dec_true fact2311) (dec_false fact2312) (dec_true fact2313) (dec_true fact2314)
    (dec_true fact2315) (dec_true fact2316) (dec_true fact2317) (dec_true fact2318) (dec_false
    fact2320) (dec_false fact2321) (dec_false fact2322) (dec_false fact2323) (dec_false fact2324)
    (dec_false fact2325) (dec_false fact2326) (dec_false fact2327) (dec_false fact2328) (dec_false
    fact2329) (dec_false fact2330) (dec_true fact2331) (dec_true fact2332) (dec_true fact2333)

/-- Existence of the indicated topological profile. -/
theorem existsRow1308 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939589088 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompactUncountableStar) × (WithTopology Bool ⊤)), inferInstance,
    realises1308⟩
-- 111111111011111100000000000111: compact-uncountable-star

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1309 : (T0Space TopologyByExample.CompactUncountableStar) ∧ (T1Space
    TopologyByExample.CompactUncountableStar) ∧ (T2Space TopologyByExample.CompactUncountableStar)
    ∧ (T25Space TopologyByExample.CompactUncountableStar) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CompactUncountableStar) ∧
    (RegularSpace TopologyByExample.CompactUncountableStar) ∧ (CompletelyRegularSpace
    TopologyByExample.CompactUncountableStar) ∧ (NormalSpace
    TopologyByExample.CompactUncountableStar) ∧ (CompletelyNormalSpace
    TopologyByExample.CompactUncountableStar) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CompactUncountableStar)) ∧ (PreconnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (LocallyConnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (LocallyPathConnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUncountableStar) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUncountableStar)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUncountableStar)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUncountableStar) ∧ (CompactSpace
    TopologyByExample.CompactUncountableStar) ∧ (ParacompactSpace
    TopologyByExample.CompactUncountableStar) := ⟨fact1137, fact887, fact886, fact1141, fact1143,
    fact906, fact910, fact914, fact913, fact919, fact980, fact963, fact962, fact926, fact895,
    fact894, fact2334, fact2335, fact1255, fact1120, fact1122, fact1124, fact1126, fact1128,
    fact1119, fact1118, fact1132, fact952, fact904, fact956⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1309 : Core.studyRow (TopologyByExample.CompactUncountableStar) = (fun i ↦
    (939589119 : Nat).testBit i.val) :=
  Core.mk_realises 939589119 (dec_true fact1137) (dec_true fact887) (dec_true fact886) (dec_true
    fact1141) (dec_true fact1143) (dec_true fact906) (dec_true fact910) (dec_true fact914)
    (dec_true fact913) (dec_false fact919) (dec_true fact980) (dec_true fact963) (dec_true fact962)
    (dec_true fact926) (dec_true fact895) (dec_true fact894) (dec_false fact2334) (dec_false
    fact2335) (dec_false fact1255) (dec_false fact1120) (dec_false fact1122) (dec_false fact1124)
    (dec_false fact1126) (dec_false fact1128) (dec_false fact1119) (dec_false fact1118) (dec_false
    fact1132) (dec_true fact952) (dec_true fact904) (dec_true fact956)

/-- Existence of the indicated topological profile. -/
theorem existsRow1309 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939589119 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompactUncountableStar), inferInstance, realises1309⟩
-- 100000000010000011000000000111: wedge(sierpinski-space, compact-dispersion-cantor)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1311 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor))) :=
    ⟨fact2340, fact2341, fact2348, fact2350, fact2352, fact2356, fact2358, fact2359, fact2361,
    fact2363, fact2365, fact2367, fact2369, fact2371, fact2373, fact2375, fact2377, fact2376,
    fact2378, fact2379, fact2382, fact2384, fact2388, fact2390, fact2391, fact2393, fact2395,
    fact2399, fact2400, fact2402⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1311 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.CompactDispersionCantor)) = (fun i ↦ (939721729 : Nat).testBit i.val) :=
  Core.mk_realises 939721729 (dec_true fact2340) (dec_false fact2341) (dec_false fact2348)
    (dec_false fact2350) (dec_false fact2352) (dec_false fact2356) (dec_false fact2358) (dec_false
    fact2359) (dec_false fact2361) (dec_false fact2363) (dec_true fact2365) (dec_false fact2367)
    (dec_false fact2369) (dec_false fact2371) (dec_false fact2373) (dec_false fact2375) (dec_true
    fact2377) (dec_true fact2376) (dec_false fact2378) (dec_false fact2379) (dec_false fact2382)
    (dec_false fact2384) (dec_false fact2388) (dec_false fact2390) (dec_false fact2391) (dec_false
    fact2393) (dec_false fact2395) (dec_true fact2399) (dec_true fact2400) (dec_true fact2402)

/-- Existence of the indicated topological profile. -/
theorem existsRow1311 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939721729 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.CompactDispersionCantor)),
    inferInstance, realises1311⟩
-- 100000000010000000100000000111: product(cofinite-naturals, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1313 : (T0Space ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom))) ∧
    (¬(T1Space ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((CofiniteTopology ℕ)
    × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom))))
    ∧ (¬(DiscreteTopology ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom))) ∧ (CompactSpace ((CofiniteTopology
    ℕ) × (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace ((CofiniteTopology ℕ) ×
    (TopologyByExample.IntegerBroom))) := ⟨fact2403, fact2404, fact2405, fact2406, fact2407,
    fact2408, fact2409, fact2410, fact2411, fact2412, fact2413, fact2414, fact2415, fact2416,
    fact2417, fact2418, fact2419, fact2420, fact2421, fact2422, fact2423, fact2424, fact2425,
    fact2426, fact2427, fact2428, fact2429, fact2430, fact2431, fact2432⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1313 : Core.studyRow ((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)) =
    (fun i ↦ (939787265 : Nat).testBit i.val) :=
  Core.mk_realises 939787265 (dec_true fact2403) (dec_false fact2404) (dec_false fact2405)
    (dec_false fact2406) (dec_false fact2407) (dec_false fact2408) (dec_false fact2409) (dec_false
    fact2410) (dec_false fact2411) (dec_false fact2412) (dec_true fact2413) (dec_false fact2414)
    (dec_false fact2415) (dec_false fact2416) (dec_false fact2417) (dec_false fact2418) (dec_false
    fact2419) (dec_false fact2420) (dec_true fact2421) (dec_false fact2422) (dec_false fact2423)
    (dec_false fact2424) (dec_false fact2425) (dec_false fact2426) (dec_false fact2427) (dec_false
    fact2428) (dec_false fact2429) (dec_true fact2430) (dec_true fact2431) (dec_true fact2432)

/-- Existence of the indicated topological profile. -/
theorem existsRow1313 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939787265 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) × (TopologyByExample.IntegerBroom)), inferInstance, realises1313⟩
-- 100000000011100000100000000111: product(cofinite-reals, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1323 : (T0Space ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom))) ∧
    (¬(T1Space ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space ((CofiniteTopology ℝ)
    × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(NormalSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom))) ∧
    (TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))
    ∧ (¬(LocallyConnectedSpace ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(LocallyPathConnectedSpace ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom))))
    ∧ (¬(DiscreteTopology ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom))) ∧ (CompactSpace ((CofiniteTopology
    ℝ) × (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace ((CofiniteTopology ℝ) ×
    (TopologyByExample.IntegerBroom))) := ⟨fact2433, fact2434, fact2435, fact2436, fact2437,
    fact2438, fact2439, fact2440, fact2441, fact2442, fact2443, fact2444, fact2445, fact2446,
    fact2447, fact2448, fact2449, fact2450, fact2451, fact2452, fact2453, fact2454, fact2455,
    fact2456, fact2457, fact2458, fact2459, fact2460, fact2461, fact2462⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1323 : Core.studyRow ((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)) =
    (fun i ↦ (939793409 : Nat).testBit i.val) :=
  Core.mk_realises 939793409 (dec_true fact2433) (dec_false fact2434) (dec_false fact2435)
    (dec_false fact2436) (dec_false fact2437) (dec_false fact2438) (dec_false fact2439) (dec_false
    fact2440) (dec_false fact2441) (dec_false fact2442) (dec_true fact2443) (dec_true fact2444)
    (dec_true fact2445) (dec_false fact2446) (dec_false fact2447) (dec_false fact2448) (dec_false
    fact2449) (dec_false fact2450) (dec_true fact2451) (dec_false fact2452) (dec_false fact2453)
    (dec_false fact2454) (dec_false fact2455) (dec_false fact2456) (dec_false fact2457) (dec_false
    fact2458) (dec_false fact2459) (dec_true fact2460) (dec_true fact2461) (dec_true fact2462)

/-- Existence of the indicated topological profile. -/
theorem existsRow1323 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793409 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (TopologyByExample.IntegerBroom)), inferInstance, realises1323⟩
-- 000000000010010000100000000111: product(cofinite-naturals, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1329 : (¬(T0Space ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧ (¬(T1Space
    ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ×
    (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) × (WithTopology Bool
    ⊤)))) ∧ (¬(RegularSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(CompletelyRegularSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧ (¬(NormalSpace
    ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology
    ℕ) × (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) × (WithTopology
    Bool ⊤)))) ∧ (PreconnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))) ∧
    (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))))
    ∧ (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool
    ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) × (WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) × (WithTopology Bool
    ⊤))) ∧ (CompactSpace ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))) ∧ (ParacompactSpace
    ((CofiniteTopology ℕ) × (WithTopology Bool ⊤))) := ⟨fact2463, fact2464, fact2465, fact2466,
    fact2467, fact2468, fact2469, fact2470, fact2471, fact2472, fact2473, fact2474, fact2475,
    fact2476, fact2477, fact2478, fact2479, fact2480, fact2481, fact2482, fact2483, fact2484,
    fact2485, fact2486, fact2487, fact2488, fact2489, fact2490, fact2491, fact2492⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1329 : Core.studyRow ((CofiniteTopology ℕ) × (WithTopology Bool ⊤)) = (fun i ↦
    (939795456 : Nat).testBit i.val) :=
  Core.mk_realises 939795456 (dec_false fact2463) (dec_false fact2464) (dec_false fact2465)
    (dec_false fact2466) (dec_false fact2467) (dec_false fact2468) (dec_false fact2469) (dec_false
    fact2470) (dec_false fact2471) (dec_false fact2472) (dec_true fact2473) (dec_false fact2474)
    (dec_false fact2475) (dec_true fact2476) (dec_false fact2477) (dec_false fact2478) (dec_false
    fact2479) (dec_false fact2480) (dec_true fact2481) (dec_false fact2482) (dec_false fact2483)
    (dec_false fact2484) (dec_false fact2485) (dec_false fact2486) (dec_false fact2487) (dec_false
    fact2488) (dec_false fact2489) (dec_true fact2490) (dec_true fact2491) (dec_true fact2492)

/-- Existence of the indicated topological profile. -/
theorem existsRow1329 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939795456 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) × (WithTopology Bool ⊤)), inferInstance, realises1329⟩
-- 110000000010010000100000000111: wedge(cofinite-naturals, cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1331 : (T0Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology
    ℝ)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (CofiniteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology
    ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology
    ℕ) (CofiniteTopology ℝ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (CofiniteTopology ℕ) (CofiniteTopology ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology
    ℝ))) := ⟨fact2493, fact2494, fact2495, fact2496, fact2497, fact2498, fact2499, fact2500,
    fact2501, fact2502, fact2503, fact2504, fact2505, fact2506, fact2507, fact2508, fact2510,
    fact2511, fact2512, fact2509, fact2513, fact2514, fact2515, fact2516, fact2517, fact2518,
    fact2519, fact2520, fact2521, fact2522⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1331 : Core.studyRow (TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ)
    (CofiniteTopology ℝ)) = (fun i ↦ (939795459 : Nat).testBit i.val) :=
  Core.mk_realises 939795459 (dec_true fact2493) (dec_true fact2494) (dec_false fact2495)
    (dec_false fact2496) (dec_false fact2497) (dec_false fact2498) (dec_false fact2499) (dec_false
    fact2500) (dec_false fact2501) (dec_false fact2502) (dec_true fact2503) (dec_false fact2504)
    (dec_false fact2505) (dec_true fact2506) (dec_false fact2507) (dec_false fact2508) (dec_false
    fact2510) (dec_false fact2511) (dec_true fact2512) (dec_false fact2509) (dec_false fact2513)
    (dec_false fact2514) (dec_false fact2515) (dec_false fact2516) (dec_false fact2517) (dec_false
    fact2518) (dec_false fact2519) (dec_true fact2520) (dec_true fact2521) (dec_true fact2522)

/-- Existence of the indicated topological profile. -/
theorem existsRow1331 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939795459 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (CofiniteTopology ℕ) (CofiniteTopology ℝ)), inferInstance,
    realises1331⟩
-- 000000000011111100100000000111: product(cofinite-reals, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1363 : (¬(T0Space ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T1Space
    ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space ((CofiniteTopology ℝ) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))))
    ∧ (¬(RegularSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧ (¬(NormalSpace ((CofiniteTopology ℝ) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (PreconnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (LocallyPathConnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧
    (CompactSpace ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) ∧ (ParacompactSpace
    ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤))) := ⟨fact2523, fact2524, fact2525, fact2526,
    fact2527, fact2528, fact2529, fact2530, fact2531, fact2532, fact2533, fact2534, fact2535,
    fact2536, fact2537, fact2538, fact2539, fact2540, fact2541, fact2542, fact2543, fact2544,
    fact2545, fact2546, fact2547, fact2548, fact2549, fact2550, fact2551, fact2552⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1363 : Core.studyRow ((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)) = (fun i ↦
    (939850752 : Nat).testBit i.val) :=
  Core.mk_realises 939850752 (dec_false fact2523) (dec_false fact2524) (dec_false fact2525)
    (dec_false fact2526) (dec_false fact2527) (dec_false fact2528) (dec_false fact2529) (dec_false
    fact2530) (dec_false fact2531) (dec_false fact2532) (dec_true fact2533) (dec_true fact2534)
    (dec_true fact2535) (dec_true fact2536) (dec_true fact2537) (dec_true fact2538) (dec_false
    fact2539) (dec_false fact2540) (dec_true fact2541) (dec_false fact2542) (dec_false fact2543)
    (dec_false fact2544) (dec_false fact2545) (dec_false fact2546) (dec_false fact2547) (dec_false
    fact2548) (dec_false fact2549) (dec_true fact2550) (dec_true fact2551) (dec_true fact2552)

/-- Existence of the indicated topological profile. -/
theorem existsRow1363 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939850752 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (WithTopology (ℝ) ⊤)), inferInstance, realises1363⟩
-- 110000000011111100100000000111: cofinite-reals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1365 : (T0Space (CofiniteTopology ℝ)) ∧ (T1Space (CofiniteTopology ℝ)) ∧ (¬(T2Space
    (CofiniteTopology ℝ))) ∧ (¬(T25Space (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (CofiniteTopology ℝ))) ∧ (¬(RegularSpace
    (CofiniteTopology ℝ))) ∧ (¬(CompletelyRegularSpace (CofiniteTopology ℝ))) ∧ (¬(NormalSpace
    (CofiniteTopology ℝ))) ∧ (¬(CompletelyNormalSpace (CofiniteTopology ℝ))) ∧
    (¬(PerfectlyNormalSpace (CofiniteTopology ℝ))) ∧ (PreconnectedSpace (CofiniteTopology ℝ)) ∧
    (TopologyByExample.PathPreconnectedSpace (CofiniteTopology ℝ)) ∧
    (TopologyByExample.ArcConnectedSpace (CofiniteTopology ℝ)) ∧ (LocallyConnectedSpace
    (CofiniteTopology ℝ)) ∧ (LocallyPathConnectedSpace (CofiniteTopology ℝ)) ∧
    (TopologyByExample.LocallyArcConnectedSpace (CofiniteTopology ℝ)) ∧
    (¬(TopologyByExample.BiconnectedSpace (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.HasDispersionPoint (CofiniteTopology ℝ))) ∧
    (TopologyByExample.StronglyConnectedSpace (CofiniteTopology ℝ)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (CofiniteTopology ℝ))) ∧
    (¬(TotallyDisconnectedSpace (CofiniteTopology ℝ))) ∧ (¬(TotallySeparatedSpace (CofiniteTopology
    ℝ))) ∧ (¬(ZeroDimensionalSpace (CofiniteTopology ℝ))) ∧ (¬(TopologyByExample.ScatteredSpace
    (CofiniteTopology ℝ))) ∧ (¬(DiscreteTopology (CofiniteTopology ℝ))) ∧
    (¬(TopologicalSpace.MetrizableSpace (CofiniteTopology ℝ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (CofiniteTopology ℝ))) ∧
    (TopologyByExample.CountablyMetacompactSpace (CofiniteTopology ℝ)) ∧ (CompactSpace
    (CofiniteTopology ℝ)) ∧ (ParacompactSpace (CofiniteTopology ℝ)) := ⟨Shared01.fact103,
    Shared01.fact95, Shared01.fact90, Shared01.fact104, Shared01.fact112, Shared01.fact105,
    Shared01.fact106, Shared01.fact101, Shared01.fact102, Shared01.fact121, Shared01.fact107,
    Shared01.fact120, Shared01.fact87, Shared01.fact117, Shared01.fact118, Shared01.fact116,
    Shared01.fact88, Shared01.fact115, Shared01.fact94, Shared01.fact125, Shared01.fact124,
    Shared01.fact126, Shared01.fact127, Shared01.fact123, Shared01.fact111, Shared01.fact91,
    Shared01.fact92, Shared01.fact110, Shared01.fact89, Shared01.fact119⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1365 : Core.studyRow (CofiniteTopology ℝ) = (fun i ↦ (939850755 : Nat).testBit
    i.val) :=
  Core.mk_realises 939850755 (dec_true Shared01.fact103) (dec_true Shared01.fact95) (dec_false
    Shared01.fact90) (dec_false Shared01.fact104) (dec_false Shared01.fact112) (dec_false
    Shared01.fact105) (dec_false Shared01.fact106) (dec_false Shared01.fact101) (dec_false
    Shared01.fact102) (dec_false Shared01.fact121) (dec_true Shared01.fact107) (dec_true
    Shared01.fact120) (dec_true Shared01.fact87) (dec_true Shared01.fact117) (dec_true
    Shared01.fact118) (dec_true Shared01.fact116) (dec_false Shared01.fact88) (dec_false
    Shared01.fact115) (dec_true Shared01.fact94) (dec_false Shared01.fact125) (dec_false
    Shared01.fact124) (dec_false Shared01.fact126) (dec_false Shared01.fact127) (dec_false
    Shared01.fact123) (dec_false Shared01.fact111) (dec_false Shared01.fact91) (dec_false
    Shared01.fact92) (dec_true Shared01.fact110) (dec_true Shared01.fact89) (dec_true
    Shared01.fact119)

/-- Existence of the indicated topological profile. -/
theorem existsRow1365 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939850755 : Nat).testBit i.val) :=
  ⟨(CofiniteTopology ℝ), inferInstance, realises1365⟩
-- 110000000010000000010000000111: product(compact-dispersion-cantor, compact-dispersion-cantor)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1379 : (T0Space ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor))) ∧ (T1Space
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor))) ∧
    (¬(T2Space ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(T25Space
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(RegularSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(NormalSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (PreconnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor))) ∧
    (CompactSpace ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor))) ∧ (ParacompactSpace
    ((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor))) :=
    ⟨fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560, fact2561,
    fact2562, fact2563, fact2564, fact2565, fact2566, fact2567, fact2568, fact2570, fact2571,
    fact2572, fact2574, fact2575, fact2576, fact2577, fact2578, fact2579, fact2580, fact2581,
    fact2582, fact2583, fact2584⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1379 : Core.studyRow ((TopologyByExample.CompactDispersionCantor) ×
    (TopologyByExample.CompactDispersionCantor)) = (fun i ↦ (940049411 : Nat).testBit i.val) :=
  Core.mk_realises 940049411 (dec_true fact2553) (dec_true fact2554) (dec_false fact2555)
    (dec_false fact2556) (dec_false fact2557) (dec_false fact2558) (dec_false fact2559) (dec_false
    fact2560) (dec_false fact2561) (dec_false fact2562) (dec_true fact2563) (dec_false fact2564)
    (dec_false fact2565) (dec_false fact2566) (dec_false fact2567) (dec_false fact2568) (dec_false
    fact2570) (dec_false fact2571) (dec_false fact2572) (dec_true fact2574) (dec_false fact2575)
    (dec_false fact2576) (dec_false fact2577) (dec_false fact2578) (dec_false fact2579) (dec_false
    fact2580) (dec_false fact2581) (dec_true fact2582) (dec_true fact2583) (dec_true fact2584)

/-- Existence of the indicated topological profile. -/
theorem existsRow1379 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940049411 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CompactDispersionCantor) × (TopologyByExample.CompactDispersionCantor)),
    inferInstance, realises1379⟩
-- 110000000000010000010000000111: sum(cofinite-naturals, cofinite-naturals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1383 : (T0Space ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) ∧ (T1Space
    ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) ∧ (¬(T2Space ((CofiniteTopology ℕ) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(T25Space ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))))
    ∧ (¬(RegularSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧ (¬(NormalSpace ((CofiniteTopology ℕ) ⊕
    (CofiniteTopology ℕ)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology
    ℕ)))) ∧ (¬(PerfectlyNormalSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(PreconnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (LocallyConnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) ∧
    (¬(LocallyPathConnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))
    ∧ (¬(TotallyDisconnectedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TotallySeparatedSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(ZeroDimensionalSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) ∧
    (CompactSpace ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) ∧ (ParacompactSpace
    ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ))) := ⟨fact2585, fact2586, fact2587, fact2588,
    fact2589, fact2590, fact2591, fact2592, fact2593, fact2594, fact2595, fact2596, fact2597,
    fact2598, fact2599, fact2600, fact2601, fact2602, fact2603, fact2604, fact2605, fact2606,
    fact2607, fact2608, fact2609, fact2610, fact2611, fact2612, fact2613, fact2614⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1383 : Core.studyRow ((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)) = (fun i ↦
    (940056579 : Nat).testBit i.val) :=
  Core.mk_realises 940056579 (dec_true fact2585) (dec_true fact2586) (dec_false fact2587)
    (dec_false fact2588) (dec_false fact2589) (dec_false fact2590) (dec_false fact2591) (dec_false
    fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2595) (dec_false fact2596)
    (dec_false fact2597) (dec_true fact2598) (dec_false fact2599) (dec_false fact2600) (dec_false
    fact2601) (dec_false fact2602) (dec_false fact2603) (dec_true fact2604) (dec_false fact2605)
    (dec_false fact2606) (dec_false fact2607) (dec_false fact2608) (dec_false fact2609) (dec_false
    fact2610) (dec_false fact2611) (dec_true fact2612) (dec_true fact2613) (dec_true fact2614)

/-- Existence of the indicated topological profile. -/
theorem existsRow1383 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940056579 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℕ) ⊕ (CofiniteTopology ℕ)), inferInstance, realises1383⟩
-- 110000000010000010010000000111: compact-ultrafilter-cantor

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1389 : (T0Space TopologyByExample.CompactUltrafilterCantor) ∧ (T1Space
    TopologyByExample.CompactUltrafilterCantor) ∧ (¬(T2Space
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(T25Space
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(RegularSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(NormalSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (PreconnectedSpace
    TopologyByExample.CompactUltrafilterCantor) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterCantor) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterCantor) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUltrafilterCantor)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactUltrafilterCantor) ∧ (CompactSpace
    TopologyByExample.CompactUltrafilterCantor) ∧ (ParacompactSpace
    TopologyByExample.CompactUltrafilterCantor) := ⟨fact2620, fact2622, fact2623, fact2624,
    fact2625, fact2627, fact2628, fact2618, fact2619, fact2629, fact2630, fact2631, fact2632,
    fact2633, fact2634, fact2635, fact2615, fact2621, fact2617, fact2636, fact2639, fact2640,
    fact2642, fact2643, fact2644, fact2645, fact2646, fact2649, fact2616, fact2626⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1389 : Core.studyRow (TopologyByExample.CompactUltrafilterCantor) = (fun i ↦
    (940114947 : Nat).testBit i.val) :=
  Core.mk_realises 940114947 (dec_true fact2620) (dec_true fact2622) (dec_false fact2623)
    (dec_false fact2624) (dec_false fact2625) (dec_false fact2627) (dec_false fact2628) (dec_false
    fact2618) (dec_false fact2619) (dec_false fact2629) (dec_true fact2630) (dec_false fact2631)
    (dec_false fact2632) (dec_false fact2633) (dec_false fact2634) (dec_false fact2635) (dec_true
    fact2615) (dec_false fact2621) (dec_false fact2617) (dec_true fact2636) (dec_false fact2639)
    (dec_false fact2640) (dec_false fact2642) (dec_false fact2643) (dec_false fact2644) (dec_false
    fact2645) (dec_false fact2646) (dec_true fact2649) (dec_true fact2616) (dec_true fact2626)

/-- Existence of the indicated topological profile. -/
theorem existsRow1389 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940114947 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompactUltrafilterCantor), inferInstance, realises1389⟩
-- 110000000010000011010000000111: compact-dispersion-cantor

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1390 : (T0Space TopologyByExample.CompactDispersionCantor) ∧ (T1Space
    TopologyByExample.CompactDispersionCantor) ∧ (¬(T2Space
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(T25Space
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(RegularSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(NormalSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (PreconnectedSpace
    TopologyByExample.CompactDispersionCantor) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactDispersionCantor) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactDispersionCantor) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactDispersionCantor) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactDispersionCantor)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.CompactDispersionCantor) ∧ (CompactSpace
    TopologyByExample.CompactDispersionCantor) ∧ (ParacompactSpace
    TopologyByExample.CompactDispersionCantor) := ⟨fact2339, fact2336, fact2347, fact2349,
    fact2351, fact2355, fact2357, fact2346, fact2360, fact2362, fact2364, fact2366, fact2368,
    fact2370, fact2372, fact2374, fact2344, fact2343, fact2345, fact2573, fact2381, fact2383,
    fact2387, fact2389, fact2380, fact2392, fact2394, fact2398, fact2342, fact2401⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1390 : Core.studyRow (TopologyByExample.CompactDispersionCantor) = (fun i ↦
    (940246019 : Nat).testBit i.val) :=
  Core.mk_realises 940246019 (dec_true fact2339) (dec_true fact2336) (dec_false fact2347)
    (dec_false fact2349) (dec_false fact2351) (dec_false fact2355) (dec_false fact2357) (dec_false
    fact2346) (dec_false fact2360) (dec_false fact2362) (dec_true fact2364) (dec_false fact2366)
    (dec_false fact2368) (dec_false fact2370) (dec_false fact2372) (dec_false fact2374) (dec_true
    fact2344) (dec_true fact2343) (dec_false fact2345) (dec_true fact2573) (dec_false fact2381)
    (dec_false fact2383) (dec_false fact2387) (dec_false fact2389) (dec_false fact2380) (dec_false
    fact2392) (dec_false fact2394) (dec_true fact2398) (dec_true fact2342) (dec_true fact2401)

/-- Existence of the indicated topological profile. -/
theorem existsRow1390 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940246019 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompactDispersionCantor), inferInstance, realises1390⟩
-- 110000000010000000110000000111: wedge( compact-ultrafilter-doubled-cantor,
--   compact-ultrafilter-doubled-cantor)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1391 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor))) := ⟨fact2660, fact2661, fact2665,
    fact2667, fact2670, fact2675, fact2676, fact2679, fact2681, fact2683, fact2685, fact2688,
    fact2690, fact2691, fact2692, fact2694, fact2696, fact2697, fact2698, fact2699, fact2702,
    fact2704, fact2706, fact2708, fact2709, fact2711, fact2713, fact2717, fact2718, fact2720⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1391 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)) = (fun i ↦ (940311555 : Nat).testBit
    i.val) :=
  Core.mk_realises 940311555 (dec_true fact2660) (dec_true fact2661) (dec_false fact2665)
    (dec_false fact2667) (dec_false fact2670) (dec_false fact2675) (dec_false fact2676) (dec_false
    fact2679) (dec_false fact2681) (dec_false fact2683) (dec_true fact2685) (dec_false fact2688)
    (dec_false fact2690) (dec_false fact2691) (dec_false fact2692) (dec_false fact2694) (dec_false
    fact2696) (dec_false fact2697) (dec_true fact2698) (dec_true fact2699) (dec_false fact2702)
    (dec_false fact2704) (dec_false fact2706) (dec_false fact2708) (dec_false fact2709) (dec_false
    fact2711) (dec_false fact2713) (dec_true fact2717) (dec_true fact2718) (dec_true fact2720)

/-- Existence of the indicated topological profile. -/
theorem existsRow1391 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940311555 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CompactUltrafilterDoubledCantor)
    (TopologyByExample.CompactUltrafilterDoubledCantor)), inferInstance, realises1391⟩
-- 110000000010010000110000000111: cofinite-naturals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1392 : (T0Space (CofiniteTopology ℕ)) ∧ (T1Space (CofiniteTopology ℕ)) ∧ (¬(T2Space
    (CofiniteTopology ℕ))) ∧ (¬(T25Space (CofiniteTopology ℕ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (CofiniteTopology ℕ))) ∧ (¬(RegularSpace
    (CofiniteTopology ℕ))) ∧ (¬(CompletelyRegularSpace (CofiniteTopology ℕ))) ∧ (¬(NormalSpace
    (CofiniteTopology ℕ))) ∧ (¬(CompletelyNormalSpace (CofiniteTopology ℕ))) ∧
    (¬(PerfectlyNormalSpace (CofiniteTopology ℕ))) ∧ (PreconnectedSpace (CofiniteTopology ℕ)) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (CofiniteTopology ℕ))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (CofiniteTopology ℕ))) ∧ (LocallyConnectedSpace
    (CofiniteTopology ℕ)) ∧ (¬(LocallyPathConnectedSpace (CofiniteTopology ℕ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (CofiniteTopology ℕ))) ∧
    (¬(TopologyByExample.BiconnectedSpace (CofiniteTopology ℕ))) ∧
    (¬(TopologyByExample.HasDispersionPoint (CofiniteTopology ℕ))) ∧
    (TopologyByExample.StronglyConnectedSpace (CofiniteTopology ℕ)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (CofiniteTopology ℕ)) ∧
    (¬(TotallyDisconnectedSpace (CofiniteTopology ℕ))) ∧ (¬(TotallySeparatedSpace (CofiniteTopology
    ℕ))) ∧ (¬(ZeroDimensionalSpace (CofiniteTopology ℕ))) ∧ (¬(TopologyByExample.ScatteredSpace
    (CofiniteTopology ℕ))) ∧ (¬(DiscreteTopology (CofiniteTopology ℕ))) ∧
    (¬(TopologicalSpace.MetrizableSpace (CofiniteTopology ℕ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (CofiniteTopology ℕ))) ∧
    (TopologyByExample.CountablyMetacompactSpace (CofiniteTopology ℕ)) ∧ (CompactSpace
    (CofiniteTopology ℕ)) ∧ (ParacompactSpace (CofiniteTopology ℕ)) := ⟨Shared02.fact202,
    Shared02.fact183, Shared02.fact173, Shared02.fact193, Shared02.fact194, Shared02.fact203,
    Shared02.fact188, Shared02.fact179, Shared02.fact180, Shared02.fact201, Shared02.fact189,
    Shared02.fact169, Shared02.fact170, Shared02.fact199, Shared02.fact197, Shared02.fact198,
    Shared02.fact171, Shared02.fact196, Shared02.fact177, Shared02.fact207, Shared02.fact206,
    Shared02.fact208, Shared02.fact187, Shared02.fact205, Shared02.fact192, Shared02.fact174,
    Shared02.fact175, Shared02.fact191, Shared02.fact172, Shared02.fact200⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1392 : Core.studyRow (CofiniteTopology ℕ) = (fun i ↦ (940319747 : Nat).testBit
    i.val) :=
  Core.mk_realises 940319747 (dec_true Shared02.fact202) (dec_true Shared02.fact183) (dec_false
    Shared02.fact173) (dec_false Shared02.fact193) (dec_false Shared02.fact194) (dec_false
    Shared02.fact203) (dec_false Shared02.fact188) (dec_false Shared02.fact179) (dec_false
    Shared02.fact180) (dec_false Shared02.fact201) (dec_true Shared02.fact189) (dec_false
    Shared02.fact169) (dec_false Shared02.fact170) (dec_true Shared02.fact199) (dec_false
    Shared02.fact197) (dec_false Shared02.fact198) (dec_false Shared02.fact171) (dec_false
    Shared02.fact196) (dec_true Shared02.fact177) (dec_true Shared02.fact207) (dec_false
    Shared02.fact206) (dec_false Shared02.fact208) (dec_false Shared02.fact187) (dec_false
    Shared02.fact205) (dec_false Shared02.fact192) (dec_false Shared02.fact174) (dec_false
    Shared02.fact175) (dec_true Shared02.fact191) (dec_true Shared02.fact172) (dec_true
    Shared02.fact200)

/-- Existence of the indicated topological profile. -/
theorem existsRow1392 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940319747 : Nat).testBit i.val) :=
  ⟨(CofiniteTopology ℕ), inferInstance, realises1392⟩
-- 110000000010000010110000000111: compact-ultrafilter-doubled-cantor

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1393 : (T0Space TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (T1Space
    TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (¬(T2Space
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(T25Space
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(RegularSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(NormalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (PreconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.CompactUltrafilterDoubledCantor)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.CompactUltrafilterDoubledCantor)
    ∧ (CompactSpace TopologyByExample.CompactUltrafilterDoubledCantor) ∧ (ParacompactSpace
    TopologyByExample.CompactUltrafilterDoubledCantor) := ⟨fact2659, fact2656, fact2664, fact2666,
    fact2669, fact2674, fact2673, fact2678, fact2680, fact2682, fact2684, fact2687, fact2689,
    fact2652, fact2653, fact2693, fact2650, fact2651, fact2668, fact2686, fact2701, fact2703,
    fact2705, fact2707, fact2700, fact2710, fact2712, fact2716, fact2662, fact2719⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1393 : Core.studyRow (TopologyByExample.CompactUltrafilterDoubledCantor) = (fun i
    ↦ (940377091 : Nat).testBit i.val) :=
  Core.mk_realises 940377091 (dec_true fact2659) (dec_true fact2656) (dec_false fact2664)
    (dec_false fact2666) (dec_false fact2669) (dec_false fact2674) (dec_false fact2673) (dec_false
    fact2678) (dec_false fact2680) (dec_false fact2682) (dec_true fact2684) (dec_false fact2687)
    (dec_false fact2689) (dec_false fact2652) (dec_false fact2653) (dec_false fact2693) (dec_true
    fact2650) (dec_false fact2651) (dec_true fact2668) (dec_true fact2686) (dec_false fact2701)
    (dec_false fact2703) (dec_false fact2705) (dec_false fact2707) (dec_false fact2700) (dec_false
    fact2710) (dec_false fact2712) (dec_true fact2716) (dec_true fact2662) (dec_true fact2719)

/-- Existence of the indicated topological profile. -/
theorem existsRow1393 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940377091 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompactUltrafilterDoubledCantor), inferInstance, realises1393⟩
-- 110000000010010010110000000111: compact-ultrafilter-topology

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1394 : (T0Space TopologyByExample.CompactUltrafilterTopology) ∧ (T1Space
    TopologyByExample.CompactUltrafilterTopology) ∧ (¬(T2Space
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(T25Space
    TopologyByExample.CompactUltrafilterTopology)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CompactUltrafilterTopology))
    ∧ (¬(RegularSpace TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(NormalSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (PreconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (LocallyConnectedSpace
    TopologyByExample.CompactUltrafilterTopology) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CompactUltrafilterTopology)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CompactUltrafilterTopology) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CompactUltrafilterTopology) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(DiscreteTopology
    TopologyByExample.CompactUltrafilterTopology)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.CompactUltrafilterTopology)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.CompactUltrafilterTopology))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.CompactUltrafilterTopology) ∧
    (CompactSpace TopologyByExample.CompactUltrafilterTopology) ∧ (ParacompactSpace
    TopologyByExample.CompactUltrafilterTopology) := ⟨fact2723, fact2722, fact2729, fact2730,
    fact2733, fact2734, fact2735, fact2738, fact2739, fact2740, fact2741, fact2736, fact2743,
    fact2731, fact2744, fact2746, fact2725, fact2726, fact2732, fact2721, fact2747, fact2748,
    fact2749, fact2750, fact2745, fact2751, fact2752, fact2755, fact2724, fact2756⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1394 : Core.studyRow (TopologyByExample.CompactUltrafilterTopology) = (fun i ↦
    (940385283 : Nat).testBit i.val) :=
  Core.mk_realises 940385283 (dec_true fact2723) (dec_true fact2722) (dec_false fact2729)
    (dec_false fact2730) (dec_false fact2733) (dec_false fact2734) (dec_false fact2735) (dec_false
    fact2738) (dec_false fact2739) (dec_false fact2740) (dec_true fact2741) (dec_false fact2736)
    (dec_false fact2743) (dec_true fact2731) (dec_false fact2744) (dec_false fact2746) (dec_true
    fact2725) (dec_false fact2726) (dec_true fact2732) (dec_true fact2721) (dec_false fact2747)
    (dec_false fact2748) (dec_false fact2749) (dec_false fact2750) (dec_false fact2745) (dec_false
    fact2751) (dec_false fact2752) (dec_true fact2755) (dec_true fact2724) (dec_true fact2756)

/-- Existence of the indicated topological profile. -/
theorem existsRow1394 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940385283 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CompactUltrafilterTopology), inferInstance, realises1394⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard02
