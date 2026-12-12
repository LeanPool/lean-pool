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
public import LeanPool.TopologyByExample.Spaces.AlexandroffSquare
public import LeanPool.TopologyByExample.Spaces.AppertSpace
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart01
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.DuncanSpace
public import LeanPool.TopologyByExample.Spaces.ErdosClosure
public import LeanPool.TopologyByExample.Spaces.ErdosNormExtension
public import LeanPool.TopologyByExample.Spaces.ErdosProfile
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RoyLattice
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.SuslinCantorCone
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
import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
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
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard00.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness498 : (¬(T0Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) ∧
    (¬(T25Space (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (CompletelyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(CompactSpace (TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))))) ∧ (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))))) :=
    ⟨fact1358, fact1359, fact1360, fact1361, fact1362, fact1363, fact1364, fact1366, fact1368,
    fact1367, fact1370, fact1369, fact1371, fact1372, fact1373, fact1374, fact1376, fact1377,
    fact1378, fact1379, fact1380, fact1381, fact1382, fact1383, fact1385, fact1384, fact1386,
    fact1387, fact1388, fact1389⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises498 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingExampleH.Space))) = (fun i ↦
    (134225888 : Nat).testBit i.val) :=
  Core.mk_realises 134225888 (dec_false fact1358) (dec_false fact1359) (dec_false fact1360)
    (dec_false fact1361) (dec_false fact1362) (dec_true fact1363) (dec_true fact1364) (dec_true
    fact1366) (dec_true fact1368) (dec_true fact1367) (dec_true fact1370) (dec_true fact1369)
    (dec_true fact1371) (dec_false fact1372) (dec_false fact1373) (dec_false fact1374) (dec_false
    fact1376) (dec_false fact1377) (dec_false fact1378) (dec_false fact1379) (dec_false fact1380)
    (dec_false fact1381) (dec_false fact1382) (dec_false fact1383) (dec_false fact1385) (dec_false
    fact1384) (dec_false fact1386) (dec_true fact1387) (dec_false fact1388) (dec_false fact1389)

/-- Existence of the indicated topological profile. -/
theorem existsRow498 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225888 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingExampleH.Space))), inferInstance, realises498⟩
-- 111111111111100000000000000100: uniform-cone(bing-example-h)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness499 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))
    ∧ (NormalSpace (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧
    (CompletelyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))
    ∧ (PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)))) := ⟨fact1390,
    fact1391, fact1394, fact1396, fact1398, fact1320, fact1322, fact1324, fact1327, fact1326,
    fact1330, fact1314, fact1399, fact1332, fact1334, fact1400, fact1401, fact1402, fact1403,
    fact1405, fact1409, fact1410, fact1411, fact1412, fact1408, fact1407, fact1414, fact1352,
    fact1354, fact1356⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises499 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.BingExampleH.Space)) = (fun i ↦ (134225919 : Nat).testBit i.val) :=
  Core.mk_realises 134225919 (dec_true fact1390) (dec_true fact1391) (dec_true fact1394) (dec_true
    fact1396) (dec_true fact1398) (dec_true fact1320) (dec_true fact1322) (dec_true fact1324)
    (dec_true fact1327) (dec_true fact1326) (dec_true fact1330) (dec_true fact1314) (dec_true
    fact1399) (dec_false fact1332) (dec_false fact1334) (dec_false fact1400) (dec_false fact1401)
    (dec_false fact1402) (dec_false fact1403) (dec_false fact1405) (dec_false fact1409) (dec_false
    fact1410) (dec_false fact1411) (dec_false fact1412) (dec_false fact1408) (dec_false fact1407)
    (dec_false fact1414) (dec_true fact1352) (dec_false fact1354) (dec_false fact1356)

/-- Existence of the indicated topological profile. -/
theorem existsRow499 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134225919 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.BingExampleH.Space)), inferInstance,
    realises499⟩
-- 100000011011010000000000000100: wedge(long-line, open-extension(bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness551 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) := ⟨fact1417,
    fact1419, fact1421, fact1423, fact1425, fact1427, fact1429, fact1431, fact1433, fact1434,
    fact1436, fact1438, fact1440, fact1442, fact1444, fact1446, fact1449, fact1450, fact1451,
    fact1452, fact1453, fact1454, fact1455, fact1456, fact1457, fact1458, fact1459, fact1462,
    fact1463, fact1464⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises551 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (134229377 : Nat).testBit i.val) :=
  Core.mk_realises 134229377 (dec_true fact1417) (dec_false fact1419) (dec_false fact1421)
    (dec_false fact1423) (dec_false fact1425) (dec_false fact1427) (dec_false fact1429) (dec_true
    fact1431) (dec_true fact1433) (dec_false fact1434) (dec_true fact1436) (dec_true fact1438)
    (dec_false fact1440) (dec_true fact1442) (dec_false fact1444) (dec_false fact1446) (dec_false
    fact1449) (dec_false fact1450) (dec_false fact1451) (dec_false fact1452) (dec_false fact1453)
    (dec_false fact1454) (dec_false fact1455) (dec_false fact1456) (dec_false fact1457) (dec_false
    fact1458) (dec_false fact1459) (dec_true fact1462) (dec_false fact1463) (dec_false fact1464)

/-- Existence of the indicated topological profile. -/
theorem existsRow551 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229377 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))), inferInstance,
    realises551⟩
-- 000001111111011000000000000100: indiscrete-tail-blowup(bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness598 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)))) := ⟨fact1465,
    fact1466, fact1469, fact1470, fact1471, fact1472, fact1473, fact1474, fact1475, fact1476,
    fact1477, fact1467, fact1468, fact1478, fact1479, fact1480, fact1481, fact1482, fact1483,
    fact1484, fact1485, fact1486, fact1487, fact1488, fact1489, fact1491, fact1492, fact1493,
    fact1494, fact1490⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises598 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.BingHArcSpace)) = (fun i ↦ (134246368 : Nat).testBit i.val) :=
  Core.mk_realises 134246368 (dec_false fact1465) (dec_false fact1466) (dec_false fact1469)
    (dec_false fact1470) (dec_false fact1471) (dec_true fact1472) (dec_true fact1473) (dec_true
    fact1474) (dec_true fact1475) (dec_true fact1476) (dec_true fact1477) (dec_true fact1467)
    (dec_false fact1468) (dec_true fact1478) (dec_true fact1479) (dec_false fact1480) (dec_false
    fact1481) (dec_false fact1482) (dec_false fact1483) (dec_false fact1484) (dec_false fact1485)
    (dec_false fact1486) (dec_false fact1487) (dec_false fact1488) (dec_false fact1489) (dec_false
    fact1491) (dec_false fact1492) (dec_true fact1493) (dec_false fact1494) (dec_false fact1490)

/-- Existence of the indicated topological profile. -/
theorem existsRow598 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134246368 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.BingHArcSpace)), inferInstance,
    realises598⟩
-- 000001111111111000000000000100: indiscrete-loop-blowup(bing-h-arc-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness610 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)))) := ⟨fact1495,
    fact1496, fact1499, fact1500, fact1501, fact1502, fact1503, fact1504, fact1505, fact1506,
    fact1507, fact1508, fact1509, fact1510, fact1497, fact1498, fact1511, fact1512, fact1513,
    fact1514, fact1515, fact1516, fact1517, fact1518, fact1519, fact1521, fact1522, fact1523,
    fact1524, fact1520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises610 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BingHArcSpace)) = (fun i ↦ (134250464 : Nat).testBit i.val) :=
  Core.mk_realises 134250464 (dec_false fact1495) (dec_false fact1496) (dec_false fact1499)
    (dec_false fact1500) (dec_false fact1501) (dec_true fact1502) (dec_true fact1503) (dec_true
    fact1504) (dec_true fact1505) (dec_true fact1506) (dec_true fact1507) (dec_true fact1508)
    (dec_true fact1509) (dec_true fact1510) (dec_true fact1497) (dec_false fact1498) (dec_false
    fact1511) (dec_false fact1512) (dec_false fact1513) (dec_false fact1514) (dec_false fact1515)
    (dec_false fact1516) (dec_false fact1517) (dec_false fact1518) (dec_false fact1519) (dec_false
    fact1521) (dec_false fact1522) (dec_true fact1523) (dec_false fact1524) (dec_false fact1520)

/-- Existence of the indicated topological profile. -/
theorem existsRow610 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134250464 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BingHArcSpace)), inferInstance,
    realises610⟩
-- 111111111111111100000000000100: bing-h-arc-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness655 : (T0Space TopologyByExample.BingHArcSpace) ∧ (T1Space
    TopologyByExample.BingHArcSpace) ∧ (T2Space TopologyByExample.BingHArcSpace) ∧ (T25Space
    TopologyByExample.BingHArcSpace) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BingHArcSpace) ∧ (RegularSpace TopologyByExample.BingHArcSpace) ∧
    (CompletelyRegularSpace TopologyByExample.BingHArcSpace) ∧ (NormalSpace
    TopologyByExample.BingHArcSpace) ∧ (CompletelyNormalSpace TopologyByExample.BingHArcSpace) ∧
    (PerfectlyNormalSpace TopologyByExample.BingHArcSpace) ∧ (PreconnectedSpace
    TopologyByExample.BingHArcSpace) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BingHArcSpace) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.BingHArcSpace) ∧ (LocallyConnectedSpace TopologyByExample.BingHArcSpace) ∧
    (LocallyPathConnectedSpace TopologyByExample.BingHArcSpace) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.BingHArcSpace) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.BingHArcSpace)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.BingHArcSpace)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.BingHArcSpace)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BingHArcSpace)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.BingHArcSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BingHArcSpace)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.BingHArcSpace)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BingHArcSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.BingHArcSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BingHArcSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BingHArcSpace)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BingHArcSpace) ∧ (¬(CompactSpace TopologyByExample.BingHArcSpace)) ∧
    (¬(ParacompactSpace TopologyByExample.BingHArcSpace)) := ⟨Shared02.fact154, Shared02.fact153,
    Shared02.fact136, Shared02.fact167, Shared02.fact155, Shared02.fact160, Shared02.fact149,
    Shared02.fact147, Shared02.fact146, Shared02.fact145, Shared02.fact137, Shared02.fact139,
    Shared02.fact140, Shared02.fact159, Shared02.fact138, Shared02.fact158, fact1525, fact1526,
    Shared02.fact163, Shared02.fact165, Shared02.fact164, Shared02.fact166, Shared02.fact168,
    Shared02.fact161, Shared02.fact152, Shared02.fact143, Shared02.fact144, Shared02.fact151,
    Shared02.fact142, Shared02.fact141⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises655 : Core.studyRow (TopologyByExample.BingHArcSpace) = (fun i ↦ (134283263 :
    Nat).testBit i.val) :=
  Core.mk_realises 134283263 (dec_true Shared02.fact154) (dec_true Shared02.fact153) (dec_true
    Shared02.fact136) (dec_true Shared02.fact167) (dec_true Shared02.fact155) (dec_true
    Shared02.fact160) (dec_true Shared02.fact149) (dec_true Shared02.fact147) (dec_true
    Shared02.fact146) (dec_true Shared02.fact145) (dec_true Shared02.fact137) (dec_true
    Shared02.fact139) (dec_true Shared02.fact140) (dec_true Shared02.fact159) (dec_true
    Shared02.fact138) (dec_true Shared02.fact158) (dec_false fact1525) (dec_false fact1526)
    (dec_false Shared02.fact163) (dec_false Shared02.fact165) (dec_false Shared02.fact164)
    (dec_false Shared02.fact166) (dec_false Shared02.fact168) (dec_false Shared02.fact161)
    (dec_false Shared02.fact152) (dec_false Shared02.fact143) (dec_false Shared02.fact144)
    (dec_true Shared02.fact151) (dec_false Shared02.fact142) (dec_false Shared02.fact141)

/-- Existence of the indicated topological profile. -/
theorem existsRow655 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134283263 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BingHArcSpace), inferInstance, realises655⟩
-- 111100000000000000010000000100: sum(roy-lattice-space, baire-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness745 : (T0Space ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ))) ∧ (T1Space
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ))) ∧ (T2Space
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ))) ∧ (T25Space
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ →
    ℕ)))) ∧ (¬(RegularSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(NormalSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ →
    ℕ)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ →
    ℕ)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ →
    ℕ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ
    → ℕ)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.RoyLattice.Space)
    ⊕ (ℕ → ℕ))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ →
    ℕ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ
    → ℕ))) ∧ (¬(CompactSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)))) := ⟨fact1527, fact1528,
    fact1529, fact1530, fact1531, fact1532, fact1533, fact1534, fact1535, fact1536, fact1538,
    fact1539, fact1540, fact1541, fact1542, fact1543, fact1544, fact1545, fact1546, fact1548,
    fact1549, fact1550, fact1551, fact1552, fact1553, fact1554, fact1555, fact1556, fact1557,
    fact1558⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises745 : Core.studyRow ((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)) = (fun i ↦
    (134742031 : Nat).testBit i.val) :=
  Core.mk_realises 134742031 (dec_true fact1527) (dec_true fact1528) (dec_true fact1529) (dec_true
    fact1530) (dec_false fact1531) (dec_false fact1532) (dec_false fact1533) (dec_false fact1534)
    (dec_false fact1535) (dec_false fact1536) (dec_false fact1538) (dec_false fact1539) (dec_false
    fact1540) (dec_false fact1541) (dec_false fact1542) (dec_false fact1543) (dec_false fact1544)
    (dec_false fact1545) (dec_false fact1546) (dec_true fact1548) (dec_false fact1549) (dec_false
    fact1550) (dec_false fact1551) (dec_false fact1552) (dec_false fact1553) (dec_false fact1554)
    (dec_false fact1555) (dec_true fact1556) (dec_false fact1557) (dec_false fact1558)

/-- Existence of the indicated topological profile. -/
theorem existsRow745 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742031 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.RoyLattice.Space) ⊕ (ℕ → ℕ)), inferInstance, realises745⟩
-- 111000000010010000010000000100: wedge(bernstein-connected-set, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness774 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)))) := ⟨fact1559,
    fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567, fact1568,
    fact1569, fact1570, fact1571, fact1572, fact1573, fact1574, fact1576, fact1577, fact1575,
    fact1578, fact1579, fact1580, fact1581, fact1582, fact1583, fact1584, fact1585, fact1586,
    fact1587, fact1588⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises774 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.KirchSpace)) = (fun i ↦
    (134751239 : Nat).testBit i.val) :=
  Core.mk_realises 134751239 (dec_true fact1559) (dec_true fact1560) (dec_true fact1561) (dec_false
    fact1562) (dec_false fact1563) (dec_false fact1564) (dec_false fact1565) (dec_false fact1566)
    (dec_false fact1567) (dec_false fact1568) (dec_true fact1569) (dec_false fact1570) (dec_false
    fact1571) (dec_true fact1572) (dec_false fact1573) (dec_false fact1574) (dec_false fact1576)
    (dec_false fact1577) (dec_false fact1575) (dec_true fact1578) (dec_false fact1579) (dec_false
    fact1580) (dec_false fact1581) (dec_false fact1582) (dec_false fact1583) (dec_false fact1584)
    (dec_false fact1585) (dec_true fact1586) (dec_false fact1587) (dec_false fact1588)

/-- Existence of the indicated topological profile. -/
theorem existsRow774 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751239 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KirchSpace)), inferInstance, realises774⟩
-- 111111110000000000011000000100: sum( product( sum( erdos-norm-extension, omega-one), cantor-set),
--   baire-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness827 : (T0Space ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧ (T1Space
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ))) ∧ (T2Space ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ
    → Bool)) ⊕ (ℕ → ℕ))) ∧ (T25Space ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧ (RegularSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ))) ∧ (CompletelyRegularSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧ (NormalSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ))) ∧ (¬(CompletelyNormalSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧ (¬(PerfectlyNormalSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)))) ∧ (¬(PreconnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧ (¬(LocallyConnectedSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)))) ∧ (¬(LocallyPathConnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧ (TotallyDisconnectedSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ))) ∧ (¬(TotallySeparatedSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧ (¬(ZeroDimensionalSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧ (¬(DiscreteTopology
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ))) ∧ (¬(CompactSpace
    ((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)))) ∧ (¬(ParacompactSpace ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)))) := ⟨fact1590, fact1592, fact1594,
    fact1596, fact1598, fact1600, fact1602, fact1605, fact1607, fact1610, fact1613, fact1614,
    fact1615, fact1616, fact1617, fact1618, fact1619, fact1620, fact1621, fact1623, fact1626,
    fact1628, fact1630, fact1631, fact1632, fact1634, fact1636, fact1638, fact1639, fact1641⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises827 : Core.studyRow ((((TopologyByExample.ErdosNormExtension) ⊕
    (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ → ℕ)) = (fun i ↦ (135790847 : Nat).testBit
    i.val) :=
  Core.mk_realises 135790847 (dec_true fact1590) (dec_true fact1592) (dec_true fact1594) (dec_true
    fact1596) (dec_true fact1598) (dec_true fact1600) (dec_true fact1602) (dec_true fact1605)
    (dec_false fact1607) (dec_false fact1610) (dec_false fact1613) (dec_false fact1614) (dec_false
    fact1615) (dec_false fact1616) (dec_false fact1617) (dec_false fact1618) (dec_false fact1619)
    (dec_false fact1620) (dec_false fact1621) (dec_true fact1623) (dec_true fact1626) (dec_false
    fact1628) (dec_false fact1630) (dec_false fact1631) (dec_false fact1632) (dec_false fact1634)
    (dec_false fact1636) (dec_true fact1638) (dec_false fact1639) (dec_false fact1641)

/-- Existence of the indicated topological profile. -/
theorem existsRow827 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790847 : Nat).testBit i.val) :=
  ⟨((((TopologyByExample.ErdosNormExtension) ⊕ (TopologyByExample.OmegaOne)) × (ℕ → Bool)) ⊕ (ℕ →
    ℕ)), inferInstance, realises827⟩
-- 111111111100000000011000000100: sum(sum(erdos-norm-extension, baire-space), bing-example-h)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness829 : (T0Space (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (T1Space (((TopologyByExample.ErdosNormExtension) ⊕
    (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (T2Space
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))
    ∧ (T25Space (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))
    ∧ (RegularSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyRegularSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))
    ∧ (NormalSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyNormalSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))
    ∧ (PerfectlyNormalSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(PreconnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(LocallyConnectedSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ
    → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (TotallyDisconnectedSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)))
    ∧ (¬(TotallySeparatedSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ZeroDimensionalSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(DiscreteTopology
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ →
    ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (¬(CompactSpace
    (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(ParacompactSpace (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)))) := ⟨fact1643, fact1645, fact1647, fact1649, fact1651,
    fact1653, fact1655, fact1657, fact1659, fact1661, fact1663, fact1664, fact1665, fact1666,
    fact1667, fact1669, fact1670, fact1671, fact1672, fact1676, fact1678, fact1680, fact1682,
    fact1684, fact1685, fact1686, fact1687, fact1689, fact1690, fact1691⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises829 : Core.studyRow (((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕
    (TopologyByExample.BingExampleH.Space)) = (fun i ↦ (135791615 : Nat).testBit i.val) :=
  Core.mk_realises 135791615 (dec_true fact1643) (dec_true fact1645) (dec_true fact1647) (dec_true
    fact1649) (dec_true fact1651) (dec_true fact1653) (dec_true fact1655) (dec_true fact1657)
    (dec_true fact1659) (dec_true fact1661) (dec_false fact1663) (dec_false fact1664) (dec_false
    fact1665) (dec_false fact1666) (dec_false fact1667) (dec_false fact1669) (dec_false fact1670)
    (dec_false fact1671) (dec_false fact1672) (dec_true fact1676) (dec_true fact1678) (dec_false
    fact1680) (dec_false fact1682) (dec_false fact1684) (dec_false fact1685) (dec_false fact1686)
    (dec_false fact1687) (dec_true fact1689) (dec_false fact1690) (dec_false fact1691)

/-- Existence of the indicated topological profile. -/
theorem existsRow829 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135791615 : Nat).testBit i.val) :=
  ⟨(((TopologyByExample.ErdosNormExtension) ⊕ (ℕ → ℕ)) ⊕ (TopologyByExample.BingExampleH.Space)),
    inferInstance, realises829⟩
-- 111111111100000000011100000100: sum(bing-example-h, complete-erdos-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness835 : (T0Space ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (T1Space ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (T2Space ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (T25Space ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos))) ∧ (RegularSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos))) ∧
    (CompletelyRegularSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (NormalSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos))) ∧
    (TotallySeparatedSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos))) ∧ (¬(CompactSpace ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)))) := ⟨fact1692,
    fact1693, fact1694, fact1695, fact1696, fact1697, fact1698, fact1699, fact1700, fact1701,
    fact1702, fact1703, fact1704, fact1705, fact1706, fact1707, fact1708, fact1709, fact1710,
    fact1711, fact1712, fact1713, fact1714, fact1715, fact1716, fact1717, fact1718, fact1719,
    fact1720, fact1721⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises835 : Core.studyRow ((TopologyByExample.BingExampleH.Space) ⊕
    (TopologyByExample.CompleteErdos)) = (fun i ↦ (137888767 : Nat).testBit i.val) :=
  Core.mk_realises 137888767 (dec_true fact1692) (dec_true fact1693) (dec_true fact1694) (dec_true
    fact1695) (dec_true fact1696) (dec_true fact1697) (dec_true fact1698) (dec_true fact1699)
    (dec_true fact1700) (dec_true fact1701) (dec_false fact1702) (dec_false fact1703) (dec_false
    fact1704) (dec_false fact1705) (dec_false fact1706) (dec_false fact1707) (dec_false fact1708)
    (dec_false fact1709) (dec_false fact1710) (dec_true fact1711) (dec_true fact1712) (dec_true
    fact1713) (dec_false fact1714) (dec_false fact1715) (dec_false fact1716) (dec_false fact1717)
    (dec_false fact1718) (dec_true fact1719) (dec_false fact1720) (dec_false fact1721)

/-- Existence of the indicated topological profile. -/
theorem existsRow835 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137888767 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BingExampleH.Space) ⊕ (TopologyByExample.CompleteErdos)), inferInstance,
    realises835⟩
-- 000001111100000000000010000100: sum(indiscrete-pair, bing-example-h)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness839 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(T25Space ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (RegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤)
    ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space))))
    ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)))) := ⟨fact1722, fact1723,
    fact1724, fact1725, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731, fact1732,
    fact1733, fact1734, fact1735, fact1736, fact1737, fact1738, fact1739, fact1740, fact1741,
    fact1742, fact1743, fact1744, fact1745, fact1746, fact1747, fact1748, fact1749, fact1750,
    fact1751⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises839 : Core.studyRow ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.BingExampleH.Space)) = (fun i ↦ (138413024 : Nat).testBit i.val) :=
  Core.mk_realises 138413024 (dec_false fact1722) (dec_false fact1723) (dec_false fact1724)
    (dec_false fact1725) (dec_false fact1726) (dec_true fact1727) (dec_true fact1728) (dec_true
    fact1729) (dec_true fact1730) (dec_true fact1731) (dec_false fact1732) (dec_false fact1733)
    (dec_false fact1734) (dec_false fact1735) (dec_false fact1736) (dec_false fact1737) (dec_false
    fact1738) (dec_false fact1739) (dec_false fact1740) (dec_false fact1741) (dec_false fact1742)
    (dec_false fact1743) (dec_true fact1744) (dec_false fact1745) (dec_false fact1746) (dec_false
    fact1747) (dec_false fact1748) (dec_true fact1749) (dec_false fact1750) (dec_false fact1751)

/-- Existence of the indicated topological profile. -/
theorem existsRow839 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (138413024 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.BingExampleH.Space)), inferInstance, realises839⟩
-- 111111111100000000011110000100: sum(rationals, bing-example-h)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness843 : (T0Space ((ℚ) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (T1Space ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (T2Space ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (T25Space ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (RegularSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyRegularSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (NormalSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (CompletelyNormalSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (PerfectlyNormalSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ)
    ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((ℚ) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (TotallyDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (TotallySeparatedSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℚ) ⊕ (TopologyByExample.BingExampleH.Space)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((ℚ) ⊕ (TopologyByExample.BingExampleH.Space))) ∧ (¬(CompactSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) ∧ (¬(ParacompactSpace ((ℚ) ⊕
    (TopologyByExample.BingExampleH.Space)))) := ⟨fact1752, fact1753, fact1754, fact1755, fact1756,
    fact1757, fact1758, fact1759, fact1760, fact1761, fact1762, fact1763, fact1764, fact1765,
    fact1766, fact1767, fact1768, fact1769, fact1770, fact1771, fact1772, fact1773, fact1774,
    fact1775, fact1776, fact1777, fact1778, fact1779, fact1780, fact1781⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises843 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.BingExampleH.Space)) = (fun i ↦
    (142083071 : Nat).testBit i.val) :=
  Core.mk_realises 142083071 (dec_true fact1752) (dec_true fact1753) (dec_true fact1754) (dec_true
    fact1755) (dec_true fact1756) (dec_true fact1757) (dec_true fact1758) (dec_true fact1759)
    (dec_true fact1760) (dec_true fact1761) (dec_false fact1762) (dec_false fact1763) (dec_false
    fact1764) (dec_false fact1765) (dec_false fact1766) (dec_false fact1767) (dec_false fact1768)
    (dec_false fact1769) (dec_false fact1770) (dec_true fact1771) (dec_true fact1772) (dec_true
    fact1773) (dec_true fact1774) (dec_false fact1775) (dec_false fact1776) (dec_false fact1777)
    (dec_false fact1778) (dec_true fact1779) (dec_false fact1780) (dec_false fact1781)

/-- Existence of the indicated topological profile. -/
theorem existsRow843 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142083071 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.BingExampleH.Space)), inferInstance, realises843⟩
-- 111111111100000000011111000100: bing-example-h

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness881 : (T0Space TopologyByExample.BingExampleH.Space) ∧ (T1Space
    TopologyByExample.BingExampleH.Space) ∧ (T2Space TopologyByExample.BingExampleH.Space) ∧
    (T25Space TopologyByExample.BingExampleH.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BingExampleH.Space) ∧ (RegularSpace TopologyByExample.BingExampleH.Space) ∧
    (CompletelyRegularSpace TopologyByExample.BingExampleH.Space) ∧ (NormalSpace
    TopologyByExample.BingExampleH.Space) ∧ (CompletelyNormalSpace
    TopologyByExample.BingExampleH.Space) ∧ (PerfectlyNormalSpace
    TopologyByExample.BingExampleH.Space) ∧ (¬(PreconnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BingExampleH.Space)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BingExampleH.Space) ∧ (TotallyDisconnectedSpace
    TopologyByExample.BingExampleH.Space) ∧ (TotallySeparatedSpace
    TopologyByExample.BingExampleH.Space) ∧ (ZeroDimensionalSpace
    TopologyByExample.BingExampleH.Space) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.BingExampleH.Space) ∧ (¬(DiscreteTopology
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BingExampleH.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BingExampleH.Space)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BingExampleH.Space) ∧ (¬(CompactSpace TopologyByExample.BingExampleH.Space))
    ∧ (¬(ParacompactSpace TopologyByExample.BingExampleH.Space)) := ⟨fact1187, fact1188, fact1393,
    fact1395, fact1397, fact1198, fact1197, fact1202, fact1201, fact1184, fact1209, fact1211,
    fact1216, fact1220, fact1222, fact1668, fact1782, fact1783, fact1785, fact1675, fact1674,
    fact1392, fact1196, fact1186, fact1214, fact1406, fact1413, fact1240, fact1243, fact1219⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises881 : Core.studyRow (TopologyByExample.BingExampleH.Space) = (fun i ↦ (150471679 :
    Nat).testBit i.val) :=
  Core.mk_realises 150471679 (dec_true fact1187) (dec_true fact1188) (dec_true fact1393) (dec_true
    fact1395) (dec_true fact1397) (dec_true fact1198) (dec_true fact1197) (dec_true fact1202)
    (dec_true fact1201) (dec_true fact1184) (dec_false fact1209) (dec_false fact1211) (dec_false
    fact1216) (dec_false fact1220) (dec_false fact1222) (dec_false fact1668) (dec_false fact1782)
    (dec_false fact1783) (dec_false fact1785) (dec_true fact1675) (dec_true fact1674) (dec_true
    fact1392) (dec_true fact1196) (dec_true fact1186) (dec_false fact1214) (dec_false fact1406)
    (dec_false fact1413) (dec_true fact1240) (dec_false fact1243) (dec_false fact1219)

/-- Existence of the indicated topological profile. -/
theorem existsRow881 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (150471679 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BingExampleH.Space), inferInstance, realises881⟩
-- 110000000000000000000000000101: sum(baire-space, cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness884 : (T0Space ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ))) ∧ (T1Space ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ))) ∧ (¬(T2Space ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(T25Space ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(RegularSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(CompletelyRegularSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(PerfectlyNormalSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(PreconnectedSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology
    ℝ)))) ∧ (¬(LocallyConnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(LocallyPathConnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(TotallySeparatedSpace ((ℕ →
    ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(DiscreteTopology
    ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ → ℕ) ⊕
    (CofiniteTopology ℝ))) ∧ (¬(CompactSpace ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)))) ∧ (ParacompactSpace
    ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ))) := ⟨fact1786, fact1787, fact1788, fact1789, fact1790,
    fact1791, fact1792, fact1793, fact1794, fact1795, fact1797, fact1798, fact1799, fact1800,
    fact1801, fact1802, fact1803, fact1805, fact1806, fact1804, fact1807, fact1808, fact1809,
    fact1810, fact1811, fact1812, fact1813, fact1814, fact1815, fact1816⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises884 : Core.studyRow ((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)) = (fun i ↦ (671088643 :
    Nat).testBit i.val) :=
  Core.mk_realises 671088643 (dec_true fact1786) (dec_true fact1787) (dec_false fact1788)
    (dec_false fact1789) (dec_false fact1790) (dec_false fact1791) (dec_false fact1792) (dec_false
    fact1793) (dec_false fact1794) (dec_false fact1795) (dec_false fact1797) (dec_false fact1798)
    (dec_false fact1799) (dec_false fact1800) (dec_false fact1801) (dec_false fact1802) (dec_false
    fact1803) (dec_false fact1805) (dec_false fact1806) (dec_false fact1804) (dec_false fact1807)
    (dec_false fact1808) (dec_false fact1809) (dec_false fact1810) (dec_false fact1811) (dec_false
    fact1812) (dec_false fact1813) (dec_true fact1814) (dec_false fact1815) (dec_true fact1816)

/-- Existence of the indicated topological profile. -/
theorem existsRow884 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088643 : Nat).testBit i.val) :=
  ⟨((ℕ → ℕ) ⊕ (CofiniteTopology ℝ)), inferInstance, realises884⟩
-- 000001110000000000000000000101: sum(alexandroff-square, double-pointed-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness887 : (¬(T0Space ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(T1Space ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(T2Space ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (RegularSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤))) ∧ (CompletelyRegularSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤))) ∧ (NormalSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ
    × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.AlexandroffSquare)
    ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤))) ∧ (¬(CompactSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤))) := ⟨fact1817, fact1818,
    fact1819, fact1820, fact1821, fact1824, fact1825, fact1826, fact1827, fact1828, fact1830,
    fact1831, fact1832, fact1833, fact1834, fact1835, fact1836, fact1838, fact1839, fact1840,
    fact1841, fact1842, fact1843, fact1844, fact1845, fact1846, fact1847, fact1848, fact1849,
    fact1850⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises887 : Core.studyRow ((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology
    Bool ⊤)) = (fun i ↦ (671088864 : Nat).testBit i.val) :=
  Core.mk_realises 671088864 (dec_false fact1817) (dec_false fact1818) (dec_false fact1819)
    (dec_false fact1820) (dec_false fact1821) (dec_true fact1824) (dec_true fact1825) (dec_true
    fact1826) (dec_false fact1827) (dec_false fact1828) (dec_false fact1830) (dec_false fact1831)
    (dec_false fact1832) (dec_false fact1833) (dec_false fact1834) (dec_false fact1835) (dec_false
    fact1836) (dec_false fact1838) (dec_false fact1839) (dec_false fact1840) (dec_false fact1841)
    (dec_false fact1842) (dec_false fact1843) (dec_false fact1844) (dec_false fact1845) (dec_false
    fact1846) (dec_false fact1847) (dec_true fact1848) (dec_false fact1849) (dec_true fact1850)

/-- Existence of the indicated topological profile. -/
theorem existsRow887 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088864 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.AlexandroffSquare) ⊕ (ℝ × WithTopology Bool ⊤)), inferInstance, realises887⟩
-- 100000011011000000000000000101: wedge(real-line, open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness915 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) := ⟨fact1851, fact1852,
    fact1853, fact1854, fact1855, fact1856, fact1857, fact1858, fact1859, fact1860, fact1861,
    fact1862, fact1863, fact1864, fact1865, fact1866, fact1868, fact1870, fact1867, fact1872,
    fact1875, fact1877, fact1881, fact1882, fact1883, fact1885, fact1887, fact1888, fact1889,
    fact1891⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises915 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) = (fun i ↦ (671092097 :
    Nat).testBit i.val) :=
  Core.mk_realises 671092097 (dec_true fact1851) (dec_false fact1852) (dec_false fact1853)
    (dec_false fact1854) (dec_false fact1855) (dec_false fact1856) (dec_false fact1857) (dec_true
    fact1858) (dec_true fact1859) (dec_false fact1860) (dec_true fact1861) (dec_true fact1862)
    (dec_false fact1863) (dec_false fact1864) (dec_false fact1865) (dec_false fact1866) (dec_false
    fact1868) (dec_false fact1870) (dec_false fact1867) (dec_false fact1872) (dec_false fact1875)
    (dec_false fact1877) (dec_false fact1881) (dec_false fact1882) (dec_false fact1883) (dec_false
    fact1885) (dec_false fact1887) (dec_true fact1888) (dec_false fact1889) (dec_true fact1891)

/-- Existence of the indicated topological profile. -/
theorem existsRow915 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671092097 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))), inferInstance, realises915⟩
-- 000001111111000000000000000101: indiscrete-tail-blowup(uniform-cone(baire-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness917 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (ℕ → ℕ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ
    → ℕ)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (ℕ → ℕ))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ →
    ℕ)))) := ⟨fact1893, fact1894, fact1898, fact1899, fact1900, fact1902, fact1904, fact1906,
    fact1909, fact1910, fact1912, fact1896, fact1897, fact1914, fact1916, fact1917, fact1918,
    fact1919, fact1920, fact1921, fact1922, fact1923, fact1924, fact1925, fact1928, fact1929,
    fact1930, fact1932, fact1934, fact1936⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises917 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))) = (fun i ↦ (671092704 : Nat).testBit i.val) :=
  Core.mk_realises 671092704 (dec_false fact1893) (dec_false fact1894) (dec_false fact1898)
    (dec_false fact1899) (dec_false fact1900) (dec_true fact1902) (dec_true fact1904) (dec_true
    fact1906) (dec_true fact1909) (dec_true fact1910) (dec_true fact1912) (dec_true fact1896)
    (dec_false fact1897) (dec_false fact1914) (dec_false fact1916) (dec_false fact1917) (dec_false
    fact1918) (dec_false fact1919) (dec_false fact1920) (dec_false fact1921) (dec_false fact1922)
    (dec_false fact1923) (dec_false fact1924) (dec_false fact1925) (dec_false fact1928) (dec_false
    fact1929) (dec_false fact1930) (dec_true fact1932) (dec_false fact1934) (dec_true fact1936)

/-- Existence of the indicated topological profile. -/
theorem existsRow917 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671092704 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))), inferInstance,
    realises917⟩
-- 111111111011100000000000000101: wedge(long-circle, uniform-cone(baire-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness928 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ)))) := ⟨fact1938, fact1940, fact1942, fact1944, fact1946,
    fact1947, fact1948, fact1949, fact1950, fact1951, fact1952, fact1953, fact1955, fact1956,
    fact1957, fact1958, fact1961, fact1962, fact1963, fact1964, fact1965, fact1966, fact1967,
    fact1968, fact1969, fact1970, fact1971, fact1972, fact1973, fact1974⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises928 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.UniformCone (ℕ → ℕ))) = (fun i ↦ (671096319 :
    Nat).testBit i.val) :=
  Core.mk_realises 671096319 (dec_true fact1938) (dec_true fact1940) (dec_true fact1942) (dec_true
    fact1944) (dec_true fact1946) (dec_true fact1947) (dec_true fact1948) (dec_true fact1949)
    (dec_true fact1950) (dec_false fact1951) (dec_true fact1952) (dec_true fact1953) (dec_true
    fact1955) (dec_false fact1956) (dec_false fact1957) (dec_false fact1958) (dec_false fact1961)
    (dec_false fact1962) (dec_false fact1963) (dec_false fact1964) (dec_false fact1965) (dec_false
    fact1966) (dec_false fact1967) (dec_false fact1968) (dec_false fact1969) (dec_false fact1970)
    (dec_false fact1971) (dec_true fact1972) (dec_false fact1973) (dec_true fact1974)

/-- Existence of the indicated topological profile. -/
theorem existsRow928 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096319 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.UniformCone (ℕ → ℕ))), inferInstance, realises928⟩
-- 000001111111100000000000000101: indiscrete-loop-blowup(uniform-cone(baire-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness929 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (ℕ → ℕ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ
    → ℕ)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (ℕ → ℕ))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ →
    ℕ)))) := ⟨fact1975, fact1976, fact1977, fact1978, fact1979, fact1980, fact1981, fact1982,
    fact1983, fact1984, fact1985, fact1986, fact1987, fact1988, fact1989, fact1990, fact1991,
    fact1992, fact1993, fact1994, fact1995, fact1996, fact1997, fact1998, fact2000, fact2001,
    fact2002, fact2003, fact2004, fact2005⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises929 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (ℕ → ℕ))) = (fun i ↦ (671096800 : Nat).testBit i.val) :=
  Core.mk_realises 671096800 (dec_false fact1975) (dec_false fact1976) (dec_false fact1977)
    (dec_false fact1978) (dec_false fact1979) (dec_true fact1980) (dec_true fact1981) (dec_true
    fact1982) (dec_true fact1983) (dec_true fact1984) (dec_true fact1985) (dec_true fact1986)
    (dec_true fact1987) (dec_false fact1988) (dec_false fact1989) (dec_false fact1990) (dec_false
    fact1991) (dec_false fact1992) (dec_false fact1993) (dec_false fact1994) (dec_false fact1995)
    (dec_false fact1996) (dec_false fact1997) (dec_false fact1998) (dec_false fact2000) (dec_false
    fact2001) (dec_false fact2002) (dec_true fact2003) (dec_false fact2004) (dec_true fact2005)

/-- Existence of the indicated topological profile. -/
theorem existsRow929 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096800 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone (ℕ → ℕ))), inferInstance,
    realises929⟩
-- 111111111111100000000000000101: uniform-cone(appert-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness930 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧
    (T1Space (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧ (T2Space
    (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧ (T25Space
    (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.Appert)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert)))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.Appert))) := ⟨fact2006, fact2007, fact2008,
    fact2009, fact2010, fact2011, fact2012, fact2013, fact2015, fact2014, fact2017, fact2016,
    fact2018, fact2019, fact2020, fact2021, fact2026, fact2027, fact2025, fact2031, fact2032,
    fact2033, fact2036, fact2037, fact2029, fact2028, fact2038, fact2022, fact2039, fact2040⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises930 : Core.studyRow (TopologyByExample.UniformCone (TopologyByExample.Appert)) =
    (fun i ↦ (671096831 : Nat).testBit i.val) :=
  Core.mk_realises 671096831 (dec_true fact2006) (dec_true fact2007) (dec_true fact2008) (dec_true
    fact2009) (dec_true fact2010) (dec_true fact2011) (dec_true fact2012) (dec_true fact2013)
    (dec_true fact2015) (dec_true fact2014) (dec_true fact2017) (dec_true fact2016) (dec_true
    fact2018) (dec_false fact2019) (dec_false fact2020) (dec_false fact2021) (dec_false fact2026)
    (dec_false fact2027) (dec_false fact2025) (dec_false fact2031) (dec_false fact2032) (dec_false
    fact2033) (dec_false fact2036) (dec_false fact2037) (dec_false fact2029) (dec_false fact2028)
    (dec_false fact2038) (dec_true fact2022) (dec_false fact2039) (dec_true fact2040)

/-- Existence of the indicated topological profile. -/
theorem existsRow930 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096831 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.Appert)), inferInstance, realises930⟩
-- 000001111100010000000000000101: sum( bernstein-connected-set, indiscrete-loop-blowup(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness942 : (¬(T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(T1Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(T2Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(T25Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (RegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (NormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(CompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (ParacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) :=
    ⟨fact2041, fact2042, fact2043, fact2044, fact2045, fact2047, fact2049, fact2050, fact2051,
    fact2053, fact2055, fact2056, fact2057, fact2058, fact2059, fact2060, fact2061, fact2062,
    fact2063, fact2064, fact2065, fact2066, fact2067, fact2068, fact2069, fact2070, fact2071,
    fact2072, fact2073, fact2074⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises942 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦
    (671097824 : Nat).testBit i.val) :=
  Core.mk_realises 671097824 (dec_false fact2041) (dec_false fact2042) (dec_false fact2043)
    (dec_false fact2044) (dec_false fact2045) (dec_true fact2047) (dec_true fact2049) (dec_true
    fact2050) (dec_true fact2051) (dec_true fact2053) (dec_false fact2055) (dec_false fact2056)
    (dec_false fact2057) (dec_true fact2058) (dec_false fact2059) (dec_false fact2060) (dec_false
    fact2061) (dec_false fact2062) (dec_false fact2063) (dec_false fact2064) (dec_false fact2065)
    (dec_false fact2066) (dec_false fact2067) (dec_false fact2068) (dec_false fact2069) (dec_false
    fact2070) (dec_false fact2071) (dec_true fact2072) (dec_false fact2073) (dec_true fact2074)

/-- Existence of the indicated topological profile. -/
theorem existsRow942 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097824 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises942⟩
-- 100000011010010000000000000101: wedge( bernstein-connected-set, open-extension(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness952 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2075, fact2076, fact2077, fact2078,
    fact2079, fact2080, fact2081, fact2082, fact2083, fact2085, fact2086, fact2087, fact2088,
    fact2089, fact2090, fact2091, fact2093, fact2094, fact2092, fact2096, fact2097, fact2098,
    fact2099, fact2100, fact2101, fact2103, fact2104, fact2105, fact2106, fact2108⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises952 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (671098241 : Nat).testBit i.val) :=
  Core.mk_realises 671098241 (dec_true fact2075) (dec_false fact2076) (dec_false fact2077)
    (dec_false fact2078) (dec_false fact2079) (dec_false fact2080) (dec_false fact2081) (dec_true
    fact2082) (dec_true fact2083) (dec_false fact2085) (dec_true fact2086) (dec_false fact2087)
    (dec_false fact2088) (dec_true fact2089) (dec_false fact2090) (dec_false fact2091) (dec_false
    fact2093) (dec_false fact2094) (dec_false fact2092) (dec_false fact2096) (dec_false fact2097)
    (dec_false fact2098) (dec_false fact2099) (dec_false fact2100) (dec_false fact2101) (dec_false
    fact2103) (dec_false fact2104) (dec_true fact2105) (dec_false fact2106) (dec_true fact2108)

/-- Existence of the indicated topological profile. -/
theorem existsRow952 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098241 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))), inferInstance,
    realises952⟩
-- 000001111110010000000000000101: indiscrete-loop-blowup(bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness955 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) := ⟨Shared02.fact367, Shared02.fact368,
    Shared02.fact369, Shared02.fact370, Shared02.fact371, fact2046, fact2048, Shared02.fact374,
    Shared02.fact363, fact2052, fact2109, fact2110, fact2111, Shared02.fact360, Shared02.fact361,
    Shared02.fact372, fact2112, fact2113, fact2114, Shared02.fact377, Shared02.fact378,
    Shared02.fact379, Shared02.fact380, Shared02.fact376, Shared02.fact366, Shared02.fact373,
    Shared02.fact362, Shared02.fact364, Shared02.fact359, Shared02.fact375⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises955 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (671098848 : Nat).testBit i.val) :=
  Core.mk_realises 671098848 (dec_false Shared02.fact367) (dec_false Shared02.fact368) (dec_false
    Shared02.fact369) (dec_false Shared02.fact370) (dec_false Shared02.fact371) (dec_true fact2046)
    (dec_true fact2048) (dec_true Shared02.fact374) (dec_true Shared02.fact363) (dec_true fact2052)
    (dec_true fact2109) (dec_false fact2110) (dec_false fact2111) (dec_true Shared02.fact360)
    (dec_false Shared02.fact361) (dec_false Shared02.fact372) (dec_false fact2112) (dec_false
    fact2113) (dec_false fact2114) (dec_false Shared02.fact377) (dec_false Shared02.fact378)
    (dec_false Shared02.fact379) (dec_false Shared02.fact380) (dec_false Shared02.fact376)
    (dec_false Shared02.fact366) (dec_false Shared02.fact373) (dec_false Shared02.fact362)
    (dec_true Shared02.fact364) (dec_false Shared02.fact359) (dec_true Shared02.fact375)

/-- Existence of the indicated topological profile. -/
theorem existsRow955 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098848 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)),
    inferInstance, realises955⟩
-- 100000011011010000000000000101: wedge(real-line, open-extension(bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness964 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2115, fact2116, fact2117, fact2118,
    fact2119, fact2120, fact2121, fact2122, fact2123, fact2124, fact2125, fact2126, fact2127,
    fact2128, fact2129, fact2130, fact2132, fact2133, fact2131, fact2134, fact2136, fact2138,
    fact2140, fact2142, fact2144, fact2145, fact2147, fact2148, fact2149, fact2150⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises964 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦
    (671100289 : Nat).testBit i.val) :=
  Core.mk_realises 671100289 (dec_true fact2115) (dec_false fact2116) (dec_false fact2117)
    (dec_false fact2118) (dec_false fact2119) (dec_false fact2120) (dec_false fact2121) (dec_true
    fact2122) (dec_true fact2123) (dec_false fact2124) (dec_true fact2125) (dec_true fact2126)
    (dec_false fact2127) (dec_true fact2128) (dec_false fact2129) (dec_false fact2130) (dec_false
    fact2132) (dec_false fact2133) (dec_false fact2131) (dec_false fact2134) (dec_false fact2136)
    (dec_false fact2138) (dec_false fact2140) (dec_false fact2142) (dec_false fact2144) (dec_false
    fact2145) (dec_false fact2147) (dec_true fact2148) (dec_false fact2149) (dec_true fact2150)

/-- Existence of the indicated topological profile. -/
theorem existsRow964 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100289 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises964⟩
-- 000001111111010000000000000101: indiscrete-tail-blowup(uniform-cone(bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness966 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2152, fact2153, fact2157, fact2158,
    fact2159, fact2161, fact2163, fact2165, fact2168, fact2169, fact2171, fact2155, fact2156,
    fact2173, fact2175, fact2176, fact2177, fact2178, fact2179, fact2180, fact2181, fact2182,
    fact2183, fact2184, fact2187, fact2188, fact2189, fact2191, fact2193, fact2195⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises966 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦
    (671100896 : Nat).testBit i.val) :=
  Core.mk_realises 671100896 (dec_false fact2152) (dec_false fact2153) (dec_false fact2157)
    (dec_false fact2158) (dec_false fact2159) (dec_true fact2161) (dec_true fact2163) (dec_true
    fact2165) (dec_true fact2168) (dec_true fact2169) (dec_true fact2171) (dec_true fact2155)
    (dec_false fact2156) (dec_true fact2173) (dec_false fact2175) (dec_false fact2176) (dec_false
    fact2177) (dec_false fact2178) (dec_false fact2179) (dec_false fact2180) (dec_false fact2181)
    (dec_false fact2182) (dec_false fact2183) (dec_false fact2184) (dec_false fact2187) (dec_false
    fact2188) (dec_false fact2189) (dec_true fact2191) (dec_false fact2193) (dec_true fact2195)

/-- Existence of the indicated topological profile. -/
theorem existsRow966 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100896 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises966⟩
-- 000001111111110000000000000101: indiscrete-loop-blowup(uniform-cone(bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness978 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2196, fact2197, fact2198, fact2199,
    fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2206, fact2207, fact2209,
    fact2210, fact2211, fact2212, fact2213, fact2214, fact2215, fact2216, fact2217, fact2218,
    fact2219, fact2220, fact2222, fact2223, fact2224, fact2225, fact2226, fact2227⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises978 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦
    (671104992 : Nat).testBit i.val) :=
  Core.mk_realises 671104992 (dec_false fact2196) (dec_false fact2197) (dec_false fact2198)
    (dec_false fact2199) (dec_false fact2200) (dec_true fact2201) (dec_true fact2202) (dec_true
    fact2203) (dec_true fact2204) (dec_true fact2205) (dec_true fact2206) (dec_true fact2207)
    (dec_true fact2209) (dec_true fact2210) (dec_false fact2211) (dec_false fact2212) (dec_false
    fact2213) (dec_false fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217)
    (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false fact2222) (dec_false
    fact2223) (dec_false fact2224) (dec_true fact2225) (dec_false fact2226) (dec_true fact2227)

/-- Existence of the indicated topological profile. -/
theorem existsRow978 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104992 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises978⟩
-- 111111111100000000011110000101: sum(appert-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1115 : (T0Space ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (T25Space
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (RegularSpace ((TopologyByExample.Appert) ⊕ (ℚ))) ∧
    (CompletelyRegularSpace ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (NormalSpace
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (CompletelyNormalSpace ((TopologyByExample.Appert) ⊕
    (ℚ))) ∧ (PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (ZeroDimensionalSpace ((TopologyByExample.Appert) ⊕ (ℚ)))
    ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Appert) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.Appert) ⊕ (ℚ)))) ∧
    (ParacompactSpace ((TopologyByExample.Appert) ⊕ (ℚ))) := ⟨fact2228, fact2229, fact2230,
    fact2231, fact2232, fact2233, fact2234, fact2235, fact2236, fact2237, fact2240, fact2241,
    fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251, fact2238,
    fact2252, fact2253, fact2254, fact2239, fact2255, fact2256, fact2257, fact2258, fact2259⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1115 : Core.studyRow ((TopologyByExample.Appert) ⊕ (ℚ)) = (fun i ↦ (678953983 :
    Nat).testBit i.val) :=
  Core.mk_realises 678953983 (dec_true fact2228) (dec_true fact2229) (dec_true fact2230) (dec_true
    fact2231) (dec_true fact2232) (dec_true fact2233) (dec_true fact2234) (dec_true fact2235)
    (dec_true fact2236) (dec_true fact2237) (dec_false fact2240) (dec_false fact2241) (dec_false
    fact2244) (dec_false fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false fact2248)
    (dec_false fact2249) (dec_false fact2250) (dec_true fact2251) (dec_true fact2238) (dec_true
    fact2252) (dec_true fact2253) (dec_false fact2254) (dec_false fact2239) (dec_false fact2255)
    (dec_false fact2256) (dec_true fact2257) (dec_false fact2258) (dec_true fact2259)

/-- Existence of the indicated topological profile. -/
theorem existsRow1115 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (678953983 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (ℚ)), inferInstance, realises1115⟩
-- 100000010000000000000001000101: sum(appert-space, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1117 : (T0Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (¬(T1Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert)
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros))) := ⟨fact2260, fact2261,
    fact2262, fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269, fact2272,
    fact2274, fact2275, fact2276, fact2277, fact2278, fact2279, fact2282, fact2271, fact2283,
    fact2284, fact2285, fact2286, fact2273, fact2287, fact2288, fact2289, fact2290, fact2281,
    fact2280⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1117 : Core.studyRow ((TopologyByExample.Appert) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (679477377 : Nat).testBit i.val) :=
  Core.mk_realises 679477377 (dec_true fact2260) (dec_false fact2261) (dec_false fact2262)
    (dec_false fact2263) (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_true
    fact2267) (dec_false fact2268) (dec_false fact2269) (dec_false fact2272) (dec_false fact2274)
    (dec_false fact2275) (dec_false fact2276) (dec_false fact2277) (dec_false fact2278) (dec_false
    fact2279) (dec_false fact2282) (dec_false fact2271) (dec_false fact2283) (dec_false fact2284)
    (dec_false fact2285) (dec_false fact2286) (dec_true fact2273) (dec_false fact2287) (dec_false
    fact2288) (dec_false fact2289) (dec_true fact2290) (dec_false fact2281) (dec_true fact2280)

/-- Existence of the indicated topological profile. -/
theorem existsRow1117 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679477377 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance, realises1117⟩
-- 100000011000000000000001000101: sum(appert-space, open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1118 : (T0Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(T1Space ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T2Space
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(T25Space ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(RegularSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (NormalSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (ParacompactSpace ((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) := ⟨fact2291, fact2292, fact2293, fact2294, fact2295, fact2296,
    fact2297, fact2298, fact2299, fact2300, fact2303, fact2305, fact2306, fact2307, fact2308,
    fact2309, fact2310, fact2313, fact2302, fact2314, fact2315, fact2316, fact2317, fact2304,
    fact2318, fact2319, fact2320, fact2321, fact2312, fact2311⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1118 : Core.studyRow ((TopologyByExample.Appert) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) = (fun i ↦ (679477633 :
    Nat).testBit i.val) :=
  Core.mk_realises 679477633 (dec_true fact2291) (dec_false fact2292) (dec_false fact2293)
    (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false fact2297) (dec_true
    fact2298) (dec_true fact2299) (dec_false fact2300) (dec_false fact2303) (dec_false fact2305)
    (dec_false fact2306) (dec_false fact2307) (dec_false fact2308) (dec_false fact2309) (dec_false
    fact2310) (dec_false fact2313) (dec_false fact2302) (dec_false fact2314) (dec_false fact2315)
    (dec_false fact2316) (dec_false fact2317) (dec_true fact2304) (dec_false fact2318) (dec_false
    fact2319) (dec_false fact2320) (dec_true fact2321) (dec_false fact2312) (dec_true fact2311)

/-- Existence of the indicated topological profile. -/
theorem existsRow1118 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679477633 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.Appert))),
    inferInstance, realises1118⟩
-- 100000000011000000100001000101: wedge(khalimsky-line, open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1126 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) := ⟨fact2322, fact2323,
    fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332,
    fact2333, fact2334, fact2335, fact2336, fact2337, fact2342, fact2341, fact2343, fact2344,
    fact2345, fact2346, fact2347, fact2339, fact2348, fact2349, fact2350, fact2351, fact2340,
    fact2338⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1126 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension (TopologyByExample.Appert)))
    = (fun i ↦ (679742465 : Nat).testBit i.val) :=
  Core.mk_realises 679742465 (dec_true fact2322) (dec_false fact2323) (dec_false fact2324)
    (dec_false fact2325) (dec_false fact2326) (dec_false fact2327) (dec_false fact2328) (dec_false
    fact2329) (dec_false fact2330) (dec_false fact2331) (dec_true fact2332) (dec_true fact2333)
    (dec_false fact2334) (dec_false fact2335) (dec_false fact2336) (dec_false fact2337) (dec_false
    fact2342) (dec_false fact2341) (dec_true fact2343) (dec_false fact2344) (dec_false fact2345)
    (dec_false fact2346) (dec_false fact2347) (dec_true fact2339) (dec_false fact2348) (dec_false
    fact2349) (dec_false fact2350) (dec_true fact2351) (dec_false fact2340) (dec_true fact2338)

/-- Existence of the indicated topological profile. -/
theorem existsRow1126 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679742465 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))), inferInstance, realises1126⟩
-- 110000000000000000011001000101: sum(appert-space, one-point-compactification(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1130 : (T0Space ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert)))) ∧ (T1Space ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert)))) ∧ (¬(T2Space ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(T25Space ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧ (¬(RegularSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(NormalSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Appert) ⊕
    (OnePoint (TopologyByExample.Appert))))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Appert)
    ⊕ (OnePoint (TopologyByExample.Appert))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint (TopologyByExample.Appert))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert)))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.Appert) ⊕
    (OnePoint (TopologyByExample.Appert)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.Appert)
    ⊕ (OnePoint (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert)))) ∧ (¬(CompactSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))))) ∧ (ParacompactSpace
    ((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert)))) := ⟨fact2353, fact2355,
    fact2357, fact2359, fact2361, fact2363, fact2365, fact2367, fact2369, fact2371, fact2376,
    fact2379, fact2380, fact2381, fact2382, fact2383, fact2384, fact2389, fact2378, fact2392,
    fact2374, fact2394, fact2396, fact2377, fact2375, fact2397, fact2398, fact2401, fact2388,
    fact2387⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1130 : Core.studyRow ((TopologyByExample.Appert) ⊕ (OnePoint
    (TopologyByExample.Appert))) = (fun i ↦ (681050115 : Nat).testBit i.val) :=
  Core.mk_realises 681050115 (dec_true fact2353) (dec_true fact2355) (dec_false fact2357)
    (dec_false fact2359) (dec_false fact2361) (dec_false fact2363) (dec_false fact2365) (dec_false
    fact2367) (dec_false fact2369) (dec_false fact2371) (dec_false fact2376) (dec_false fact2379)
    (dec_false fact2380) (dec_false fact2381) (dec_false fact2382) (dec_false fact2383) (dec_false
    fact2384) (dec_false fact2389) (dec_false fact2378) (dec_true fact2392) (dec_true fact2374)
    (dec_false fact2394) (dec_false fact2396) (dec_true fact2377) (dec_false fact2375) (dec_false
    fact2397) (dec_false fact2398) (dec_true fact2401) (dec_false fact2388) (dec_true fact2387)

/-- Existence of the indicated topological profile. -/
theorem existsRow1130 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (681050115 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Appert) ⊕ (OnePoint (TopologyByExample.Appert))), inferInstance,
    realises1130⟩
-- 111111111100000000011111000101: appert-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1133 : (T0Space TopologyByExample.Appert) ∧ (T1Space TopologyByExample.Appert) ∧
    (T2Space TopologyByExample.Appert) ∧ (T25Space TopologyByExample.Appert) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.Appert) ∧ (RegularSpace
    TopologyByExample.Appert) ∧ (CompletelyRegularSpace TopologyByExample.Appert) ∧ (NormalSpace
    TopologyByExample.Appert) ∧ (CompletelyNormalSpace TopologyByExample.Appert) ∧
    (PerfectlyNormalSpace TopologyByExample.Appert) ∧ (¬(PreconnectedSpace
    TopologyByExample.Appert)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Appert)) ∧ (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Appert))
    ∧ (¬(LocallyConnectedSpace TopologyByExample.Appert)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.Appert)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Appert)) ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Appert)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Appert)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Appert)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Appert) ∧
    (TotallyDisconnectedSpace TopologyByExample.Appert) ∧ (TotallySeparatedSpace
    TopologyByExample.Appert) ∧ (ZeroDimensionalSpace TopologyByExample.Appert) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.Appert) ∧ (¬(DiscreteTopology
    TopologyByExample.Appert)) ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.Appert)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.Appert)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.Appert) ∧ (¬(CompactSpace
    TopologyByExample.Appert)) ∧ (ParacompactSpace TopologyByExample.Appert) := ⟨Shared02.fact37,
    Shared02.fact2, Shared02.fact1, Shared02.fact39, Shared02.fact28, Shared02.fact35,
    Shared02.fact21, Shared02.fact16, Shared02.fact15, Shared02.fact25, Shared02.fact22, fact1026,
    fact2403, Shared02.fact32, Shared02.fact33, Shared02.fact31, fact2404, fact2405,
    Shared02.fact36, Shared02.fact38, Shared02.fact19, Shared02.fact0, Shared02.fact20,
    Shared02.fact30, Shared02.fact4, Shared02.fact13, Shared02.fact14, Shared02.fact24,
    Shared02.fact9, Shared02.fact34⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1133 : Core.studyRow (TopologyByExample.Appert) = (fun i ↦ (687342591 :
    Nat).testBit i.val) :=
  Core.mk_realises 687342591 (dec_true Shared02.fact37) (dec_true Shared02.fact2) (dec_true
    Shared02.fact1) (dec_true Shared02.fact39) (dec_true Shared02.fact28) (dec_true
    Shared02.fact35) (dec_true Shared02.fact21) (dec_true Shared02.fact16) (dec_true
    Shared02.fact15) (dec_true Shared02.fact25) (dec_false Shared02.fact22) (dec_false fact1026)
    (dec_false fact2403) (dec_false Shared02.fact32) (dec_false Shared02.fact33) (dec_false
    Shared02.fact31) (dec_false fact2404) (dec_false fact2405) (dec_false Shared02.fact36)
    (dec_true Shared02.fact38) (dec_true Shared02.fact19) (dec_true Shared02.fact0) (dec_true
    Shared02.fact20) (dec_true Shared02.fact30) (dec_false Shared02.fact4) (dec_false
    Shared02.fact13) (dec_false Shared02.fact14) (dec_true Shared02.fact24) (dec_false
    Shared02.fact9) (dec_true Shared02.fact34)

/-- Existence of the indicated topological profile. -/
theorem existsRow1133 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (687342591 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Appert), inferInstance, realises1133⟩
-- 111111111100010000000000010101: sum( bernstein-connected-set, uniform-cone(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1137 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T1Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T2Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T25Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (RegularSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (ParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2407, fact2409, fact2411, fact2413,
    fact2415, fact2416, fact2417, fact2418, fact2419, fact2420, fact2422, fact2423, fact2424,
    fact2425, fact2426, fact2427, fact2428, fact2433, fact2434, fact2432, fact2435, fact2436,
    fact2437, fact2438, fact2439, fact2442, fact2443, fact2444, fact2445, fact2446⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1137 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦
    (704652287 : Nat).testBit i.val) :=
  Core.mk_realises 704652287 (dec_true fact2407) (dec_true fact2409) (dec_true fact2411) (dec_true
    fact2413) (dec_true fact2415) (dec_true fact2416) (dec_true fact2417) (dec_true fact2418)
    (dec_true fact2419) (dec_true fact2420) (dec_false fact2422) (dec_false fact2423) (dec_false
    fact2424) (dec_true fact2425) (dec_false fact2426) (dec_false fact2427) (dec_false fact2428)
    (dec_false fact2433) (dec_false fact2434) (dec_false fact2432) (dec_false fact2435) (dec_false
    fact2436) (dec_false fact2437) (dec_false fact2438) (dec_false fact2439) (dec_true fact2442)
    (dec_false fact2443) (dec_true fact2444) (dec_false fact2445) (dec_true fact2446)

/-- Existence of the indicated topological profile. -/
theorem existsRow1137 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704652287 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))), inferInstance, realises1137⟩
-- 111111111110010000000000010101: wedge( bernstein-connected-set, uniform-cone(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1138 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2447, fact2448, fact2449, fact2450,
    fact2451, fact2452, fact2453, fact2454, fact2455, fact2456, fact2457, fact2458, fact2459,
    fact2460, fact2461, fact2462, fact2464, fact2465, fact2466, fact2463, fact2467, fact2468,
    fact2469, fact2470, fact2471, fact2472, fact2473, fact2474, fact2475, fact2476⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1138 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (704653311 : Nat).testBit i.val) :=
  Core.mk_realises 704653311 (dec_true fact2447) (dec_true fact2448) (dec_true fact2449) (dec_true
    fact2450) (dec_true fact2451) (dec_true fact2452) (dec_true fact2453) (dec_true fact2454)
    (dec_true fact2455) (dec_true fact2456) (dec_true fact2457) (dec_false fact2458) (dec_false
    fact2459) (dec_true fact2460) (dec_false fact2461) (dec_false fact2462) (dec_false fact2464)
    (dec_false fact2465) (dec_false fact2466) (dec_false fact2463) (dec_false fact2467) (dec_false
    fact2468) (dec_false fact2469) (dec_false fact2470) (dec_false fact2471) (dec_true fact2472)
    (dec_false fact2473) (dec_true fact2474) (dec_false fact2475) (dec_true fact2476)

/-- Existence of the indicated topological profile. -/
theorem existsRow1138 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704653311 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))), inferInstance,
    realises1138⟩
-- 111111111111110000000000010101: uniform-cone(bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1139 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) ∧
    (PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier))) := ⟨fact2406,
    fact2408, fact2410, fact2412, fact2414, fact2160, fact2162, fact2164, fact2167, fact2166,
    fact2170, fact2154, fact2208, fact2172, fact2174, fact2477, fact2429, fact2478, fact2479,
    fact2431, fact2481, fact2482, fact2483, fact2484, fact2480, fact2441, fact2485, fact2190,
    fact2192, fact2194⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1139 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (704659455 : Nat).testBit i.val) :=
  Core.mk_realises 704659455 (dec_true fact2406) (dec_true fact2408) (dec_true fact2410) (dec_true
    fact2412) (dec_true fact2414) (dec_true fact2160) (dec_true fact2162) (dec_true fact2164)
    (dec_true fact2167) (dec_true fact2166) (dec_true fact2170) (dec_true fact2154) (dec_true
    fact2208) (dec_true fact2172) (dec_false fact2174) (dec_false fact2477) (dec_false fact2429)
    (dec_false fact2478) (dec_false fact2479) (dec_false fact2431) (dec_false fact2481) (dec_false
    fact2482) (dec_false fact2483) (dec_false fact2484) (dec_false fact2480) (dec_true fact2441)
    (dec_false fact2485) (dec_true fact2190) (dec_false fact2192) (dec_true fact2194)

/-- Existence of the indicated topological profile. -/
theorem existsRow1139 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (704659455 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.BernsteinPlane.carrier)), inferInstance,
    realises1139⟩
-- 111111111100010000010000010101: sum(bernstein-connected-set, bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1144 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T1Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (T2Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (T25Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (RegularSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (NormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (CompletelyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologicalSpace.MetrizableSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(CompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (ParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier))) :=
    ⟨fact2486, fact2487, fact2488, fact2489, fact2490, fact2491, fact2492, fact2493, fact2494,
    fact2495, fact2496, fact2497, fact2498, fact2499, fact2500, fact2501, fact2502, fact2503,
    fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2511, fact2512,
    fact2513, fact2514, fact2515⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1144 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (705176575 : Nat).testBit i.val) :=
  Core.mk_realises 705176575 (dec_true fact2486) (dec_true fact2487) (dec_true fact2488) (dec_true
    fact2489) (dec_true fact2490) (dec_true fact2491) (dec_true fact2492) (dec_true fact2493)
    (dec_true fact2494) (dec_true fact2495) (dec_false fact2496) (dec_false fact2497) (dec_false
    fact2498) (dec_true fact2499) (dec_false fact2500) (dec_false fact2501) (dec_false fact2502)
    (dec_false fact2503) (dec_false fact2504) (dec_true fact2505) (dec_false fact2506) (dec_false
    fact2507) (dec_false fact2508) (dec_false fact2509) (dec_false fact2510) (dec_true fact2511)
    (dec_false fact2512) (dec_true fact2513) (dec_false fact2514) (dec_true fact2515)

/-- Existence of the indicated topological profile. -/
theorem existsRow1144 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (705176575 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.BernsteinPlane.carrier)),
    inferInstance, realises1144⟩
-- 111111111110010000010000010101: bernstein-connected-set

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1145 : (T0Space TopologyByExample.BernsteinPlane.carrier) ∧ (T1Space
    TopologyByExample.BernsteinPlane.carrier) ∧ (T2Space TopologyByExample.BernsteinPlane.carrier)
    ∧ (T25Space TopologyByExample.BernsteinPlane.carrier) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.BernsteinPlane.carrier) ∧
    (RegularSpace TopologyByExample.BernsteinPlane.carrier) ∧ (CompletelyRegularSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (NormalSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (CompletelyNormalSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (PerfectlyNormalSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (PreconnectedSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (LocallyConnectedSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (¬(DiscreteTopology
    TopologyByExample.BernsteinPlane.carrier)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BernsteinPlane.carrier) ∧ (¬(CompactSpace
    TopologyByExample.BernsteinPlane.carrier)) ∧ (ParacompactSpace
    TopologyByExample.BernsteinPlane.carrier) := ⟨Shared02.fact122, Shared02.fact110,
    Shared02.fact108, Shared02.fact133, Shared02.fact120, Shared02.fact129, Shared02.fact112,
    Shared02.fact109, Shared02.fact106, Shared02.fact105, Shared02.fact113, Shared02.fact98,
    Shared02.fact99, Shared02.fact123, Shared02.fact127, Shared02.fact128, fact2516,
    Shared02.fact124, Shared02.fact130, Shared02.fact93, Shared02.fact131, Shared02.fact132,
    Shared02.fact135, Shared02.fact117, Shared02.fact118, Shared02.fact104, Shared02.fact103,
    Shared02.fact115, Shared02.fact102, Shared02.fact107⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1145 : Core.studyRow (TopologyByExample.BernsteinPlane.carrier) = (fun i ↦
    (705177599 : Nat).testBit i.val) :=
  Core.mk_realises 705177599 (dec_true Shared02.fact122) (dec_true Shared02.fact110) (dec_true
    Shared02.fact108) (dec_true Shared02.fact133) (dec_true Shared02.fact120) (dec_true
    Shared02.fact129) (dec_true Shared02.fact112) (dec_true Shared02.fact109) (dec_true
    Shared02.fact106) (dec_true Shared02.fact105) (dec_true Shared02.fact113) (dec_false
    Shared02.fact98) (dec_false Shared02.fact99) (dec_true Shared02.fact123) (dec_false
    Shared02.fact127) (dec_false Shared02.fact128) (dec_false fact2516) (dec_false
    Shared02.fact124) (dec_false Shared02.fact130) (dec_true Shared02.fact93) (dec_false
    Shared02.fact131) (dec_false Shared02.fact132) (dec_false Shared02.fact135) (dec_false
    Shared02.fact117) (dec_false Shared02.fact118) (dec_true Shared02.fact104) (dec_false
    Shared02.fact103) (dec_true Shared02.fact115) (dec_false Shared02.fact102) (dec_true
    Shared02.fact107)

/-- Existence of the indicated topological profile. -/
theorem existsRow1145 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (705177599 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BernsteinPlane.carrier), inferInstance, realises1145⟩
-- 111111111100000000000000011101: sum(baire-space, unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1150 : (T0Space ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (T1Space ((ℕ → ℕ) ⊕ (unitInterval)))
    ∧ (T2Space ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (T25Space ((ℕ → ℕ) ⊕ (unitInterval))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (RegularSpace ((ℕ →
    ℕ) ⊕ (unitInterval))) ∧ (CompletelyRegularSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (NormalSpace ((ℕ
    → ℕ) ⊕ (unitInterval))) ∧ (CompletelyNormalSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧
    (PerfectlyNormalSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (¬(PreconnectedSpace ((ℕ → ℕ) ⊕
    (unitInterval)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧ (¬(LocallyConnectedSpace
    ((ℕ → ℕ) ⊕ (unitInterval)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧ (¬(TotallySeparatedSpace ((ℕ → ℕ) ⊕
    (unitInterval)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ → ℕ) ⊕ (unitInterval)))) ∧ (¬(DiscreteTopology ((ℕ → ℕ)
    ⊕ (unitInterval)))) ∧ (TopologicalSpace.MetrizableSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ → ℕ) ⊕ (unitInterval))) ∧ (¬(CompactSpace ((ℕ
    → ℕ) ⊕ (unitInterval)))) ∧ (ParacompactSpace ((ℕ → ℕ) ⊕ (unitInterval))) := ⟨fact2517,
    fact2518, fact2519, fact2520, fact2521, fact2522, fact2523, fact2524, fact2525, fact2526,
    fact2528, fact2529, fact2530, fact2531, fact2532, fact2533, fact2534, fact2536, fact2537,
    fact2535, fact2538, fact2539, fact2540, fact2541, fact2542, fact2543, fact2545, fact2546,
    fact2547, fact2548⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1150 : Core.studyRow ((ℕ → ℕ) ⊕ (unitInterval)) = (fun i ↦ (771752959 :
    Nat).testBit i.val) :=
  Core.mk_realises 771752959 (dec_true fact2517) (dec_true fact2518) (dec_true fact2519) (dec_true
    fact2520) (dec_true fact2521) (dec_true fact2522) (dec_true fact2523) (dec_true fact2524)
    (dec_true fact2525) (dec_true fact2526) (dec_false fact2528) (dec_false fact2529) (dec_false
    fact2530) (dec_false fact2531) (dec_false fact2532) (dec_false fact2533) (dec_false fact2534)
    (dec_false fact2536) (dec_false fact2537) (dec_false fact2535) (dec_false fact2538) (dec_false
    fact2539) (dec_false fact2540) (dec_false fact2541) (dec_false fact2542) (dec_true fact2543)
    (dec_true fact2545) (dec_true fact2546) (dec_false fact2547) (dec_true fact2548)

/-- Existence of the indicated topological profile. -/
theorem existsRow1150 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (771752959 : Nat).testBit i.val) :=
  ⟨((ℕ → ℕ) ⊕ (unitInterval)), inferInstance, realises1150⟩
-- 111111111100000000010000011101: sum(baire-space, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1155 : (T0Space ((ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T1Space ((ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PreconnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ
    → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallySeparatedSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ →
    ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (TopologicalSpace.MetrizableSpace ((ℕ → ℕ)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(CompactSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (ParacompactSpace ((ℕ → ℕ) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2549, fact2550, fact2551, fact2552,
    fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560, fact2561,
    fact2562, fact2563, fact2564, fact2565, fact2567, fact2568, fact2569, fact2570, fact2571,
    fact2572, fact2573, fact2574, fact2575, fact2576, fact2577, fact2578, fact2579⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1155 : Core.studyRow ((ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)) =
    (fun i ↦ (772277247 : Nat).testBit i.val) :=
  Core.mk_realises 772277247 (dec_true fact2549) (dec_true fact2550) (dec_true fact2551) (dec_true
    fact2552) (dec_true fact2553) (dec_true fact2554) (dec_true fact2555) (dec_true fact2556)
    (dec_true fact2557) (dec_true fact2558) (dec_false fact2559) (dec_false fact2560) (dec_false
    fact2561) (dec_false fact2562) (dec_false fact2563) (dec_false fact2564) (dec_false fact2565)
    (dec_false fact2567) (dec_false fact2568) (dec_true fact2569) (dec_false fact2570) (dec_false
    fact2571) (dec_false fact2572) (dec_false fact2573) (dec_false fact2574) (dec_true fact2575)
    (dec_true fact2576) (dec_true fact2577) (dec_false fact2578) (dec_true fact2579)

/-- Existence of the indicated topological profile. -/
theorem existsRow1155 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (772277247 : Nat).testBit i.val) :=
  ⟨((ℕ → ℕ) ⊕ (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1155⟩
-- 111111111100000000011110011101: baire-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1160 : (T0Space (ℕ → ℕ)) ∧ (T1Space (ℕ → ℕ)) ∧ (T2Space (ℕ → ℕ)) ∧ (T25Space (ℕ →
    ℕ)) ∧ (TopologyByExample.FunctionallyHausdorffSpace (ℕ → ℕ)) ∧ (RegularSpace (ℕ → ℕ)) ∧
    (CompletelyRegularSpace (ℕ → ℕ)) ∧ (NormalSpace (ℕ → ℕ)) ∧ (CompletelyNormalSpace (ℕ → ℕ)) ∧
    (PerfectlyNormalSpace (ℕ → ℕ)) ∧ (¬(PreconnectedSpace (ℕ → ℕ))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (ℕ → ℕ))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (ℕ → ℕ))) ∧ (¬(LocallyConnectedSpace (ℕ → ℕ))) ∧ (¬(LocallyPathConnectedSpace (ℕ → ℕ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ → ℕ))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (ℕ → ℕ))) ∧ (¬(TopologyByExample.HasDispersionPoint (ℕ → ℕ))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (ℕ → ℕ))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (ℕ → ℕ)) ∧ (TotallyDisconnectedSpace (ℕ → ℕ)) ∧
    (TotallySeparatedSpace (ℕ → ℕ)) ∧ (ZeroDimensionalSpace (ℕ → ℕ)) ∧
    (¬(TopologyByExample.ScatteredSpace (ℕ → ℕ))) ∧ (¬(DiscreteTopology (ℕ → ℕ))) ∧
    (TopologicalSpace.MetrizableSpace (ℕ → ℕ)) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace (ℕ →
    ℕ)) ∧ (TopologyByExample.CountablyMetacompactSpace (ℕ → ℕ)) ∧ (¬(CompactSpace (ℕ → ℕ))) ∧
    (ParacompactSpace (ℕ → ℕ)) := ⟨fact1132, fact1134, fact1136, fact1138, fact1140, fact1142,
    fact1144, fact1148, fact1151, fact1150, fact2580, fact2581, fact2582, fact1159, fact1161,
    fact1163, fact2583, fact2590, fact2591, fact1547, fact1625, fact2592, fact2593, fact1172,
    fact1174, fact1146, fact2544, fact1179, fact1181, fact1147⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1160 : Core.studyRow (ℕ → ℕ) = (fun i ↦ (779617279 : Nat).testBit i.val) :=
  Core.mk_realises 779617279 (dec_true fact1132) (dec_true fact1134) (dec_true fact1136) (dec_true
    fact1138) (dec_true fact1140) (dec_true fact1142) (dec_true fact1144) (dec_true fact1148)
    (dec_true fact1151) (dec_true fact1150) (dec_false fact2580) (dec_false fact2581) (dec_false
    fact2582) (dec_false fact1159) (dec_false fact1161) (dec_false fact1163) (dec_false fact2583)
    (dec_false fact2590) (dec_false fact2591) (dec_true fact1547) (dec_true fact1625) (dec_true
    fact2592) (dec_true fact2593) (dec_false fact1172) (dec_false fact1174) (dec_true fact1146)
    (dec_true fact2544) (dec_true fact1179) (dec_false fact1181) (dec_true fact1147)

/-- Existence of the indicated topological profile. -/
theorem existsRow1160 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (779617279 : Nat).testBit i.val) :=
  ⟨(ℕ → ℕ), inferInstance, realises1160⟩
-- 000001110000000000000000000111: sum( alexandroff-square, indiscrete-loop-blowup(
--   alexandroff-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1168 : (¬(T0Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T1Space
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T2Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T25Space
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (RegularSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (NormalSpace ((TopologyByExample.AlexandroffSquare)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (CompactSpace ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (ParacompactSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) := ⟨fact2595, fact2597, fact2599, fact2601, fact2603,
    fact2605, fact2607, fact2609, fact2610, fact2611, fact2613, fact2614, fact2615, fact2616,
    fact2617, fact2618, fact2619, fact2620, fact2621, fact2622, fact2623, fact2624, fact2625,
    fact2626, fact2627, fact2628, fact2629, fact2631, fact2633, fact2635⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1168 : Core.studyRow ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) = (fun i ↦
    (939524320 : Nat).testBit i.val) :=
  Core.mk_realises 939524320 (dec_false fact2595) (dec_false fact2597) (dec_false fact2599)
    (dec_false fact2601) (dec_false fact2603) (dec_true fact2605) (dec_true fact2607) (dec_true
    fact2609) (dec_false fact2610) (dec_false fact2611) (dec_false fact2613) (dec_false fact2614)
    (dec_false fact2615) (dec_false fact2616) (dec_false fact2617) (dec_false fact2618) (dec_false
    fact2619) (dec_false fact2620) (dec_false fact2621) (dec_false fact2622) (dec_false fact2623)
    (dec_false fact2624) (dec_false fact2625) (dec_false fact2626) (dec_false fact2627) (dec_false
    fact2628) (dec_false fact2629) (dec_true fact2631) (dec_true fact2633) (dec_true fact2635)

/-- Existence of the indicated topological profile. -/
theorem existsRow1168 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524320 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))), inferInstance, realises1168⟩
-- 111111110000000000000000000111: sum(alexandroff-square, alexandroff-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1169 : (T0Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (T1Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (T2Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (T25Space ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare))) ∧
    (RegularSpace ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))
    ∧ (CompletelyRegularSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (NormalSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare))) ∧ (CompactSpace ((TopologyByExample.AlexandroffSquare)
    ⊕ (TopologyByExample.AlexandroffSquare))) ∧ (ParacompactSpace
    ((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare))) := ⟨fact2636,
    fact2637, fact2638, fact2640, fact2642, fact2643, fact2644, fact2645, fact2646, fact2647,
    fact2648, fact2649, fact2650, fact2651, fact2652, fact2653, fact2654, fact2656, fact2657,
    fact2655, fact2658, fact2659, fact2660, fact2661, fact2662, fact2663, fact2664, fact2665,
    fact2666, fact2667⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1169 : Core.studyRow ((TopologyByExample.AlexandroffSquare) ⊕
    (TopologyByExample.AlexandroffSquare)) = (fun i ↦ (939524351 : Nat).testBit i.val) :=
  Core.mk_realises 939524351 (dec_true fact2636) (dec_true fact2637) (dec_true fact2638) (dec_true
    fact2640) (dec_true fact2642) (dec_true fact2643) (dec_true fact2644) (dec_true fact2645)
    (dec_false fact2646) (dec_false fact2647) (dec_false fact2648) (dec_false fact2649) (dec_false
    fact2650) (dec_false fact2651) (dec_false fact2652) (dec_false fact2653) (dec_false fact2654)
    (dec_false fact2656) (dec_false fact2657) (dec_false fact2655) (dec_false fact2658) (dec_false
    fact2659) (dec_false fact2660) (dec_false fact2661) (dec_false fact2662) (dec_false fact2663)
    (dec_false fact2664) (dec_true fact2665) (dec_true fact2666) (dec_true fact2667)

/-- Existence of the indicated topological profile. -/
theorem existsRow1169 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524351 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.AlexandroffSquare) ⊕ (TopologyByExample.AlexandroffSquare)), inferInstance,
    realises1169⟩
-- 100000011010000000000000000111: wedge(closed-long-ray, open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1184 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) := ⟨fact2668, fact2669,
    fact2670, fact2671, fact2672, fact2673, fact2674, fact2675, fact2676, fact2677, fact2678,
    fact2679, fact2680, fact2681, fact2682, fact2683, fact2686, fact2687, fact2685, fact2688,
    fact2689, fact2690, fact2691, fact2692, fact2693, fact2694, fact2695, fact2696, fact2684,
    fact2697⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1184 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (TopologyByExample.Appert))) = (fun
    i ↦ (939525505 : Nat).testBit i.val) :=
  Core.mk_realises 939525505 (dec_true fact2668) (dec_false fact2669) (dec_false fact2670)
    (dec_false fact2671) (dec_false fact2672) (dec_false fact2673) (dec_false fact2674) (dec_true
    fact2675) (dec_true fact2676) (dec_false fact2677) (dec_true fact2678) (dec_false fact2679)
    (dec_false fact2680) (dec_false fact2681) (dec_false fact2682) (dec_false fact2683) (dec_false
    fact2686) (dec_false fact2687) (dec_false fact2685) (dec_false fact2688) (dec_false fact2689)
    (dec_false fact2690) (dec_false fact2691) (dec_false fact2692) (dec_false fact2693) (dec_false
    fact2694) (dec_false fact2695) (dec_true fact2696) (dec_true fact2684) (dec_true fact2697)

/-- Existence of the indicated topological profile. -/
theorem existsRow1184 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525505 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))), inferInstance, realises1184⟩
-- 100000000011000000000000000111: wedge(alexandroff-square, closed-extension(alexandroff-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1190 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare)))) := ⟨fact2700,
    fact2702, fact2704, fact2706, fact2708, fact2710, fact2712, fact2717, fact2718, fact2719,
    fact2722, fact2723, fact2725, fact2726, fact2727, fact2728, fact2730, fact2732, fact2729,
    fact2733, fact2734, fact2735, fact2736, fact2737, fact2738, fact2739, fact2740, fact2744,
    fact2746, fact2748⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1190 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.AlexandroffSquare) (TopologyByExample.ClosedExtension
    (TopologyByExample.AlexandroffSquare))) = (fun i ↦ (939527169 : Nat).testBit i.val) :=
  Core.mk_realises 939527169 (dec_true fact2700) (dec_false fact2702) (dec_false fact2704)
    (dec_false fact2706) (dec_false fact2708) (dec_false fact2710) (dec_false fact2712) (dec_false
    fact2717) (dec_false fact2718) (dec_false fact2719) (dec_true fact2722) (dec_true fact2723)
    (dec_false fact2725) (dec_false fact2726) (dec_false fact2727) (dec_false fact2728) (dec_false
    fact2730) (dec_false fact2732) (dec_false fact2729) (dec_false fact2733) (dec_false fact2734)
    (dec_false fact2735) (dec_false fact2736) (dec_false fact2737) (dec_false fact2738) (dec_false
    fact2739) (dec_false fact2740) (dec_true fact2744) (dec_true fact2746) (dec_true fact2748)

/-- Existence of the indicated topological profile. -/
theorem existsRow1190 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527169 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.AlexandroffSquare)
    (TopologyByExample.ClosedExtension (TopologyByExample.AlexandroffSquare))), inferInstance,
    realises1190⟩
-- 000001110011000000000000000111: indiscrete-tail-blowup(alexandroff-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1194 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare))) := ⟨fact2749,
    fact2750, fact2753, fact2754, fact2755, fact2756, fact2757, fact2758, fact2759, fact2760,
    fact2761, fact2751, fact2752, fact2762, fact2763, fact2764, fact2765, fact2766, fact2767,
    fact2768, fact2769, fact2770, fact2771, fact2772, fact2773, fact2774, fact2775, fact2776,
    fact2777, fact2778⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1194 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.AlexandroffSquare)) = (fun i ↦ (939527392 : Nat).testBit i.val) :=
  Core.mk_realises 939527392 (dec_false fact2749) (dec_false fact2750) (dec_false fact2753)
    (dec_false fact2754) (dec_false fact2755) (dec_true fact2756) (dec_true fact2757) (dec_true
    fact2758) (dec_false fact2759) (dec_false fact2760) (dec_true fact2761) (dec_true fact2751)
    (dec_false fact2752) (dec_false fact2762) (dec_false fact2763) (dec_false fact2764) (dec_false
    fact2765) (dec_false fact2766) (dec_false fact2767) (dec_false fact2768) (dec_false fact2769)
    (dec_false fact2770) (dec_false fact2771) (dec_false fact2772) (dec_false fact2773) (dec_false
    fact2774) (dec_false fact2775) (dec_true fact2776) (dec_true fact2777) (dec_true fact2778)

/-- Existence of the indicated topological profile. -/
theorem existsRow1194 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527392 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.AlexandroffSquare)), inferInstance,
    realises1194⟩
-- 000000011011000000000000000111: indiscrete-loop-blowup(open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1195 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) := ⟨fact2779, fact2780,
    fact2783, fact2784, fact2785, fact2782, fact2786, fact2787, fact2788, fact2789, fact2790,
    fact2791, fact2792, fact2793, fact2794, fact2795, fact2796, fact2797, fact2798, fact2799,
    fact2800, fact2801, fact2802, fact2803, fact2804, fact2805, fact2806, fact2807, fact2808,
    fact2809⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1195 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) = (fun i ↦ (939527552 :
    Nat).testBit i.val) :=
  Core.mk_realises 939527552 (dec_false fact2779) (dec_false fact2780) (dec_false fact2783)
    (dec_false fact2784) (dec_false fact2785) (dec_false fact2782) (dec_false fact2786) (dec_true
    fact2787) (dec_true fact2788) (dec_false fact2789) (dec_true fact2790) (dec_true fact2791)
    (dec_false fact2792) (dec_false fact2793) (dec_false fact2794) (dec_false fact2795) (dec_false
    fact2796) (dec_false fact2797) (dec_false fact2798) (dec_false fact2799) (dec_false fact2800)
    (dec_false fact2801) (dec_false fact2802) (dec_false fact2803) (dec_false fact2804) (dec_false
    fact2805) (dec_false fact2806) (dec_true fact2807) (dec_true fact2808) (dec_true fact2809)

/-- Existence of the indicated topological profile. -/
theorem existsRow1195 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527552 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))), inferInstance, realises1195⟩
-- 000001110011100000000000000111: indiscrete-loop-blowup(alexandroff-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1204 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) := ⟨fact2594,
    fact2596, fact2598, fact2600, fact2602, fact2604, fact2606, fact2608, fact2810, fact2811,
    fact2812, fact2813, fact2814, fact2815, fact2816, fact2817, fact2818, fact2819, fact2820,
    fact2821, fact2822, fact2823, fact2824, fact2825, fact2826, fact2827, fact2828, fact2630,
    fact2632, fact2634⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1204 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)) = (fun i ↦ (939531488 : Nat).testBit i.val) :=
  Core.mk_realises 939531488 (dec_false fact2594) (dec_false fact2596) (dec_false fact2598)
    (dec_false fact2600) (dec_false fact2602) (dec_true fact2604) (dec_true fact2606) (dec_true
    fact2608) (dec_false fact2810) (dec_false fact2811) (dec_true fact2812) (dec_true fact2813)
    (dec_true fact2814) (dec_false fact2815) (dec_false fact2816) (dec_false fact2817) (dec_false
    fact2818) (dec_false fact2819) (dec_false fact2820) (dec_false fact2821) (dec_false fact2822)
    (dec_false fact2823) (dec_false fact2824) (dec_false fact2825) (dec_false fact2826) (dec_false
    fact2827) (dec_false fact2828) (dec_true fact2630) (dec_true fact2632) (dec_true fact2634)

/-- Existence of the indicated topological profile. -/
theorem existsRow1204 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531488 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)), inferInstance,
    realises1204⟩
-- 111111110011100000000000000111: alexandroff-square

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1205 : (T0Space TopologyByExample.AlexandroffSquare) ∧ (T1Space
    TopologyByExample.AlexandroffSquare) ∧ (T2Space TopologyByExample.AlexandroffSquare) ∧
    (T25Space TopologyByExample.AlexandroffSquare) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.AlexandroffSquare) ∧ (RegularSpace TopologyByExample.AlexandroffSquare) ∧
    (CompletelyRegularSpace TopologyByExample.AlexandroffSquare) ∧ (NormalSpace
    TopologyByExample.AlexandroffSquare) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.AlexandroffSquare)) ∧ (PreconnectedSpace TopologyByExample.AlexandroffSquare)
    ∧ (TopologyByExample.PathPreconnectedSpace TopologyByExample.AlexandroffSquare) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.AlexandroffSquare) ∧
    (¬(LocallyConnectedSpace TopologyByExample.AlexandroffSquare)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(DiscreteTopology
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.AlexandroffSquare)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.AlexandroffSquare)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.AlexandroffSquare) ∧ (CompactSpace TopologyByExample.AlexandroffSquare) ∧
    (ParacompactSpace TopologyByExample.AlexandroffSquare) := ⟨Shared01.fact29, Shared01.fact16,
    Shared01.fact6, fact2639, fact2641, fact1823, Shared01.fact8, Shared01.fact23, Shared01.fact5,
    Shared01.fact19, Shared01.fact10, Shared01.fact9, Shared01.fact0, Shared01.fact14,
    Shared01.fact21, Shared01.fact22, fact2829, fact2830, Shared01.fact28, Shared01.fact31,
    Shared01.fact30, Shared01.fact32, Shared01.fact34, Shared01.fact27, Shared01.fact15,
    Shared01.fact3, Shared01.fact4, Shared01.fact13, Shared01.fact1, Shared01.fact24⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1205 : Core.studyRow (TopologyByExample.AlexandroffSquare) = (fun i ↦ (939531519 :
    Nat).testBit i.val) :=
  Core.mk_realises 939531519 (dec_true Shared01.fact29) (dec_true Shared01.fact16) (dec_true
    Shared01.fact6) (dec_true fact2639) (dec_true fact2641) (dec_true fact1823) (dec_true
    Shared01.fact8) (dec_true Shared01.fact23) (dec_false Shared01.fact5) (dec_false
    Shared01.fact19) (dec_true Shared01.fact10) (dec_true Shared01.fact9) (dec_true Shared01.fact0)
    (dec_false Shared01.fact14) (dec_false Shared01.fact21) (dec_false Shared01.fact22) (dec_false
    fact2829) (dec_false fact2830) (dec_false Shared01.fact28) (dec_false Shared01.fact31)
    (dec_false Shared01.fact30) (dec_false Shared01.fact32) (dec_false Shared01.fact34) (dec_false
    Shared01.fact27) (dec_false Shared01.fact15) (dec_false Shared01.fact3) (dec_false
    Shared01.fact4) (dec_true Shared01.fact13) (dec_true Shared01.fact1) (dec_true Shared01.fact24)

/-- Existence of the indicated topological profile. -/
theorem existsRow1205 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531519 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.AlexandroffSquare), inferInstance, realises1205⟩
-- 000000010011100000100000000111: open-extension(indiscrete-loop-blowup(alexandroff-square))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1325 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (NormalSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare)))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare)))) := ⟨fact2831, fact2832, fact2833, fact2834, fact2835,
    fact2836, fact2837, fact2838, fact2839, fact2840, fact2841, fact2842, fact2843, fact2844,
    fact2845, fact2846, fact2847, fact2848, fact2849, fact2850, fact2851, fact2852, fact2853,
    fact2854, fact2855, fact2856, fact2857, fact2859, fact2860, fact2861⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1325 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.AlexandroffSquare))) = (fun i ↦
    (939793536 : Nat).testBit i.val) :=
  Core.mk_realises 939793536 (dec_false fact2831) (dec_false fact2832) (dec_false fact2833)
    (dec_false fact2834) (dec_false fact2835) (dec_false fact2836) (dec_false fact2837) (dec_true
    fact2838) (dec_false fact2839) (dec_false fact2840) (dec_true fact2841) (dec_true fact2842)
    (dec_true fact2843) (dec_false fact2844) (dec_false fact2845) (dec_false fact2846) (dec_false
    fact2847) (dec_false fact2848) (dec_true fact2849) (dec_false fact2850) (dec_false fact2851)
    (dec_false fact2852) (dec_false fact2853) (dec_false fact2854) (dec_false fact2855) (dec_false
    fact2856) (dec_false fact2857) (dec_true fact2859) (dec_true fact2860) (dec_true fact2861)

/-- Existence of the indicated topological profile. -/
theorem existsRow1325 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793536 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.AlexandroffSquare))), inferInstance, realises1325⟩
-- 100000010011100000100000000111: open-extension(alexandroff-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1326 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare))) := ⟨fact2862, fact2863, fact2864, fact2865, fact2866,
    fact2867, fact2868, fact2869, fact2870, fact2871, fact2872, fact2873, fact2874, fact2875,
    fact2876, fact2877, fact2878, fact2879, fact2880, fact2881, fact2882, fact2883, fact2884,
    fact2885, fact2886, fact2887, fact2888, fact2890, fact2891, fact2892⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1326 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.AlexandroffSquare)) = (fun i ↦ (939793537 : Nat).testBit i.val) :=
  Core.mk_realises 939793537 (dec_true fact2862) (dec_false fact2863) (dec_false fact2864)
    (dec_false fact2865) (dec_false fact2866) (dec_false fact2867) (dec_false fact2868) (dec_true
    fact2869) (dec_false fact2870) (dec_false fact2871) (dec_true fact2872) (dec_true fact2873)
    (dec_true fact2874) (dec_false fact2875) (dec_false fact2876) (dec_false fact2877) (dec_false
    fact2878) (dec_false fact2879) (dec_true fact2880) (dec_false fact2881) (dec_false fact2882)
    (dec_false fact2883) (dec_false fact2884) (dec_false fact2885) (dec_false fact2886) (dec_false
    fact2887) (dec_false fact2888) (dec_true fact2890) (dec_true fact2891) (dec_true fact2892)

/-- Existence of the indicated topological profile. -/
theorem existsRow1326 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793537 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.AlexandroffSquare)), inferInstance,
    realises1326⟩
-- 100000011011010000100000000111: open-extension(bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1338 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(RegularSpace (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier))) := ⟨fact1416,
    fact1418, fact1420, fact1422, fact1424, fact1426, fact1428, fact1430, fact1432, fact2084,
    fact1435, fact1437, fact1439, fact1441, fact1443, fact1445, fact2893, fact1447, fact2894,
    fact2095, fact2135, fact2137, fact2139, fact2141, fact2143, fact2102, fact2146, fact1461,
    fact2895, fact2107⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1338 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.BernsteinPlane.carrier)) = (fun i ↦ (939797889 : Nat).testBit i.val) :=
  Core.mk_realises 939797889 (dec_true fact1416) (dec_false fact1418) (dec_false fact1420)
    (dec_false fact1422) (dec_false fact1424) (dec_false fact1426) (dec_false fact1428) (dec_true
    fact1430) (dec_true fact1432) (dec_false fact2084) (dec_true fact1435) (dec_true fact1437)
    (dec_false fact1439) (dec_true fact1441) (dec_false fact1443) (dec_false fact1445) (dec_false
    fact2893) (dec_false fact1447) (dec_true fact2894) (dec_false fact2095) (dec_false fact2135)
    (dec_false fact2137) (dec_false fact2139) (dec_false fact2141) (dec_false fact2143) (dec_false
    fact2102) (dec_false fact2146) (dec_true fact1461) (dec_true fact2895) (dec_true fact2107)

/-- Existence of the indicated topological profile. -/
theorem existsRow1338 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797889 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.BernsteinPlane.carrier)), inferInstance,
    realises1338⟩
-- 100000011011000000100001000111: open-extension(open-extension(appert-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1420 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (TopologyByExample.Appert))))
    ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (TopologyByExample.Appert))))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (TopologyByExample.Appert))))
    ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (TopologyByExample.Appert))))
    ∧ (CompactSpace (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.Appert)))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert)))) := ⟨fact2896, fact2902,
    fact2906, fact2907, fact2911, fact2914, fact2915, fact2898, fact2916, fact2901, fact2917,
    fact2918, fact2920, fact2921, fact2922, fact2923, fact2925, fact2924, fact2908, fact2926,
    fact2928, fact2929, fact2932, fact2919, fact2927, fact2933, fact2934, fact2936, fact2903,
    fact2937⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1420 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.Appert))) = (fun i ↦ (948178305 :
    Nat).testBit i.val) :=
  Core.mk_realises 948178305 (dec_true fact2896) (dec_false fact2902) (dec_false fact2906)
    (dec_false fact2907) (dec_false fact2911) (dec_false fact2914) (dec_false fact2915) (dec_true
    fact2898) (dec_true fact2916) (dec_false fact2901) (dec_true fact2917) (dec_true fact2918)
    (dec_false fact2920) (dec_false fact2921) (dec_false fact2922) (dec_false fact2923) (dec_false
    fact2925) (dec_false fact2924) (dec_true fact2908) (dec_false fact2926) (dec_false fact2928)
    (dec_false fact2929) (dec_false fact2932) (dec_true fact2919) (dec_false fact2927) (dec_false
    fact2933) (dec_false fact2934) (dec_true fact2936) (dec_true fact2903) (dec_true fact2937)

/-- Existence of the indicated topological profile. -/
theorem existsRow1420 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948178305 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.OpenExtension (TopologyByExample.Appert))),
    inferInstance, realises1420⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard00
