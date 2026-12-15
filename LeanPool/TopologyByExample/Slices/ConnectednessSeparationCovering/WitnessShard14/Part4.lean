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
import LeanPool.TopologyByExample.Spaces.ArensPlane
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneInterval
public import LeanPool.TopologyByExample.Spaces.ScatteredOmegaOneNatTail
public import LeanPool.TopologyByExample.Spaces.ScottArensBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.ScottArensSquare
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
public import LeanPool.TopologyByExample.Spaces.SolomonVariant
public import LeanPool.TopologyByExample.Spaces.SolomonVariantDouble
public import LeanPool.TopologyByExample.Spaces.SplitIntervalPseudoArc
public import LeanPool.TopologyByExample.Spaces.SplitOriginHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.StationaryGraphQuotients
public import LeanPool.TopologyByExample.Spaces.SwingleProfiles
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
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
public import LeanPool.TopologyByExample.Theorems.PathlessCone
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard14.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness410 : (T0Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T1Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(T2Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(T25Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(RegularSpace ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace ((TopologyByExample.TwoLimitSequence)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace ((TopologyByExample.TwoLimitSequence)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)))) := ⟨fact1382,
    fact1383, fact1384, fact1385, fact1386, fact1387, fact1388, fact1389, fact1390, fact1391,
    fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1400, fact1401, fact1402,
    fact1403, fact1404, fact1405, fact1406, fact1407, fact1408, fact1409, fact1410, fact1411,
    fact1412, fact1413⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises410 : Core.studyRow ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.SolomonScattered)) = (fun i ↦ (9961475 : Nat).testBit i.val) :=
  Core.mk_realises 9961475 (dec_true fact1382) (dec_true fact1383) (dec_false fact1384) (dec_false
    fact1385) (dec_false fact1386) (dec_false fact1387) (dec_false fact1388) (dec_false fact1389)
    (dec_false fact1390) (dec_false fact1391) (dec_false fact1394) (dec_false fact1395) (dec_false
    fact1396) (dec_false fact1397) (dec_false fact1398) (dec_false fact1399) (dec_false fact1400)
    (dec_false fact1401) (dec_false fact1402) (dec_true fact1403) (dec_true fact1404) (dec_false
    fact1405) (dec_false fact1406) (dec_true fact1407) (dec_false fact1408) (dec_false fact1409)
    (dec_false fact1410) (dec_false fact1411) (dec_false fact1412) (dec_false fact1413)

/-- Existence of the indicated topological profile. -/
theorem existsRow410 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961475 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.SolomonScattered)), inferInstance,
    realises410⟩
-- 111111110000000000011001000000: sum( stationary-graph-double-quotient, sum(
--   one-point-compactification( mad-psi-space), balogh-dowker))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness417 : (T0Space ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (T1Space
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (T2Space ((TopologyByExample.StationaryGraph.SpaceNotTS)
    ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space)))) ∧ (T25Space
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (RegularSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (NormalSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(CompactSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))))) := ⟨fact1416, fact1419, fact1420, fact1426, fact1427,
    fact1429, fact1430, fact1431, fact1432, fact1433, fact1437, fact1438, fact1439, fact1445,
    fact1447, fact1449, fact1450, fact1451, fact1452, fact1454, fact1455, fact1456, fact1458,
    fact1459, fact1460, fact1462, fact1464, fact1465, fact1468, fact1470⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises417 : Core.studyRow ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint
    (TopologyByExample.MADPsiSpace)) ⊕ (TopologyByExample.Balogh.Space))) = (fun i ↦ (9961727 :
    Nat).testBit i.val) :=
  Core.mk_realises 9961727 (dec_true fact1416) (dec_true fact1419) (dec_true fact1420) (dec_true
    fact1426) (dec_true fact1427) (dec_true fact1429) (dec_true fact1430) (dec_true fact1431)
    (dec_false fact1432) (dec_false fact1433) (dec_false fact1437) (dec_false fact1438) (dec_false
    fact1439) (dec_false fact1445) (dec_false fact1447) (dec_false fact1449) (dec_false fact1450)
    (dec_false fact1451) (dec_false fact1452) (dec_true fact1454) (dec_true fact1455) (dec_false
    fact1456) (dec_false fact1458) (dec_true fact1459) (dec_false fact1460) (dec_false fact1462)
    (dec_false fact1464) (dec_false fact1465) (dec_false fact1468) (dec_false fact1470)

/-- Existence of the indicated topological profile. -/
theorem existsRow417 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (9961727 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ ((OnePoint (TopologyByExample.MADPsiSpace)) ⊕
    (TopologyByExample.Balogh.Space))), inferInstance, realises417⟩
-- 111110000000000000011101000000: sum(irregular-lattice, solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness418 : (T0Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T1Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T2Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (T25Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (¬(RegularSpace ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace ((TopologyByExample.IrregularLattice)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (TotallySeparatedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace ((TopologyByExample.IrregularLattice)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)))) := ⟨fact1471,
    fact1472, fact1473, fact1474, fact1475, fact1476, fact1477, fact1478, fact1479, fact1480,
    fact1482, fact1483, fact1484, fact1485, fact1486, fact1487, fact1488, fact1489, fact1490,
    fact1491, fact1492, fact1493, fact1494, fact1495, fact1496, fact1497, fact1498, fact1499,
    fact1500, fact1501⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises418 : Core.studyRow ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.SolomonScattered)) = (fun i ↦ (12058655 : Nat).testBit i.val) :=
  Core.mk_realises 12058655 (dec_true fact1471) (dec_true fact1472) (dec_true fact1473) (dec_true
    fact1474) (dec_true fact1475) (dec_false fact1476) (dec_false fact1477) (dec_false fact1478)
    (dec_false fact1479) (dec_false fact1480) (dec_false fact1482) (dec_false fact1483) (dec_false
    fact1484) (dec_false fact1485) (dec_false fact1486) (dec_false fact1487) (dec_false fact1488)
    (dec_false fact1489) (dec_false fact1490) (dec_true fact1491) (dec_true fact1492) (dec_true
    fact1493) (dec_false fact1494) (dec_true fact1495) (dec_false fact1496) (dec_false fact1497)
    (dec_false fact1498) (dec_false fact1499) (dec_false fact1500) (dec_false fact1501)

/-- Existence of the indicated topological profile. -/
theorem existsRow418 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (12058655 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.SolomonScattered)), inferInstance,
    realises418⟩
-- 111111000000000000011101000000: sum(mysior-space, solomon-scattered)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness419 : (T0Space ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))
    ∧ (T1Space ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T2Space
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered))) ∧ (T25Space
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (RegularSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(NormalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonScattered)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (TotallyDisconnectedSpace ((TopologyByExample.Mysior)
    ⊕ (TopologyByExample.SolomonScattered))) ∧ (TotallySeparatedSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)))) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) ∧ (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)))) := ⟨fact1502, fact1503, fact1504, fact1505, fact1506,
    fact1507, fact1508, fact1509, fact1510, fact1511, fact1512, fact1513, fact1514, fact1515,
    fact1516, fact1517, fact1518, fact1519, fact1520, fact1521, fact1522, fact1523, fact1524,
    fact1525, fact1526, fact1527, fact1528, fact1529, fact1530, fact1531⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises419 : Core.studyRow ((TopologyByExample.Mysior) ⊕
    (TopologyByExample.SolomonScattered)) = (fun i ↦ (12058687 : Nat).testBit i.val) :=
  Core.mk_realises 12058687 (dec_true fact1502) (dec_true fact1503) (dec_true fact1504) (dec_true
    fact1505) (dec_true fact1506) (dec_true fact1507) (dec_false fact1508) (dec_false fact1509)
    (dec_false fact1510) (dec_false fact1511) (dec_false fact1512) (dec_false fact1513) (dec_false
    fact1514) (dec_false fact1515) (dec_false fact1516) (dec_false fact1517) (dec_false fact1518)
    (dec_false fact1519) (dec_false fact1520) (dec_true fact1521) (dec_true fact1522) (dec_true
    fact1523) (dec_false fact1524) (dec_true fact1525) (dec_false fact1526) (dec_false fact1527)
    (dec_false fact1528) (dec_false fact1529) (dec_false fact1530) (dec_false fact1531)

/-- Existence of the indicated topological profile. -/
theorem existsRow419 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (12058687 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (TopologyByExample.SolomonScattered)), inferInstance, realises419⟩
-- 111111100000000000011101000000: solomon-scattered

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness420 : (T0Space TopologyByExample.SolomonScattered) ∧ (T1Space
    TopologyByExample.SolomonScattered) ∧ (T2Space TopologyByExample.SolomonScattered) ∧ (T25Space
    TopologyByExample.SolomonScattered) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SolomonScattered) ∧ (RegularSpace TopologyByExample.SolomonScattered) ∧
    (CompletelyRegularSpace TopologyByExample.SolomonScattered) ∧ (¬(NormalSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(PreconnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SolomonScattered)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SolomonScattered)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SolomonScattered) ∧ (TotallyDisconnectedSpace
    TopologyByExample.SolomonScattered) ∧ (TotallySeparatedSpace
    TopologyByExample.SolomonScattered) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SolomonScattered)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.SolomonScattered) ∧ (¬(DiscreteTopology TopologyByExample.SolomonScattered))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.SolomonScattered)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.SolomonScattered)) ∧
    (¬(TopologyByExample.CountablyMetacompactSpace TopologyByExample.SolomonScattered)) ∧
    (¬(CompactSpace TopologyByExample.SolomonScattered)) ∧ (¬(ParacompactSpace
    TopologyByExample.SolomonScattered)) := ⟨Shared03.fact1132, Shared03.fact1133,
    Shared03.fact1112, Shared03.fact1135, Shared03.fact1124, Shared03.fact1131, Shared03.fact1120,
    Shared03.fact1113, Shared03.fact1119, Shared03.fact1130, fact1532, fact1533, fact1535,
    Shared03.fact1127, Shared03.fact1128, Shared03.fact1125, fact1536, fact1537, fact1539,
    Shared03.fact1134, Shared03.fact1126, Shared03.fact1111, Shared03.fact1116, Shared03.fact1115,
    Shared03.fact1123, Shared03.fact1117, Shared03.fact1118, Shared03.fact1121, Shared03.fact1114,
    Shared03.fact1129⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises420 : Core.studyRow (TopologyByExample.SolomonScattered) = (fun i ↦ (12058751 :
    Nat).testBit i.val) :=
  Core.mk_realises 12058751 (dec_true Shared03.fact1132) (dec_true Shared03.fact1133) (dec_true
    Shared03.fact1112) (dec_true Shared03.fact1135) (dec_true Shared03.fact1124) (dec_true
    Shared03.fact1131) (dec_true Shared03.fact1120) (dec_false Shared03.fact1113) (dec_false
    Shared03.fact1119) (dec_false Shared03.fact1130) (dec_false fact1532) (dec_false fact1533)
    (dec_false fact1535) (dec_false Shared03.fact1127) (dec_false Shared03.fact1128) (dec_false
    Shared03.fact1125) (dec_false fact1536) (dec_false fact1537) (dec_false fact1539) (dec_true
    Shared03.fact1134) (dec_true Shared03.fact1126) (dec_true Shared03.fact1111) (dec_false
    Shared03.fact1116) (dec_true Shared03.fact1115) (dec_false Shared03.fact1123) (dec_false
    Shared03.fact1117) (dec_false Shared03.fact1118) (dec_false Shared03.fact1121) (dec_false
    Shared03.fact1114) (dec_false Shared03.fact1129)

/-- Existence of the indicated topological profile. -/
theorem existsRow420 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (12058751 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SolomonScattered), inferInstance, realises420⟩
-- 000000010010000000000000000100: product(indiscrete-pair, scattered-omega-one-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness457 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(CompletelyRegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (NormalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(CompletelyNormalSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (PreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(CompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ParacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)))) := ⟨fact1541,
    fact1542, fact1543, fact1544, fact1545, fact1555, fact1557, fact1561, fact1563, fact1565,
    fact1566, fact1569, fact1570, fact1572, fact1574, fact1575, fact1576, fact1577, fact1578,
    fact1579, fact1580, fact1581, fact1585, fact1586, fact1587, fact1588, fact1589, fact1591,
    fact1592, fact1594⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises457 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.ScatteredOmegaOneInterval)) = (fun i ↦ (134218880 : Nat).testBit i.val) :=
  Core.mk_realises 134218880 (dec_false fact1541) (dec_false fact1542) (dec_false fact1543)
    (dec_false fact1544) (dec_false fact1545) (dec_false fact1555) (dec_false fact1557) (dec_true
    fact1561) (dec_false fact1563) (dec_false fact1565) (dec_true fact1566) (dec_false fact1569)
    (dec_false fact1570) (dec_false fact1572) (dec_false fact1574) (dec_false fact1575) (dec_false
    fact1576) (dec_false fact1577) (dec_false fact1578) (dec_false fact1579) (dec_false fact1580)
    (dec_false fact1581) (dec_false fact1585) (dec_false fact1586) (dec_false fact1587) (dec_false
    fact1588) (dec_false fact1589) (dec_true fact1591) (dec_false fact1592) (dec_false fact1594)

/-- Existence of the indicated topological profile. -/
theorem existsRow457 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134218880 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.ScatteredOmegaOneInterval)), inferInstance,
    realises457⟩
-- 000000010011000000000000000100: indiscrete-tail-blowup( uniform-cone(
--   scattered-omega-one-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness472 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))))) := ⟨fact1596, fact1597, fact1601, fact1602,
    fact1603, fact1605, fact1607, fact1609, fact1611, fact1613, fact1615, fact1599, fact1600,
    fact1617, fact1619, fact1620, fact1621, fact1622, fact1623, fact1624, fact1625, fact1626,
    fact1627, fact1628, fact1631, fact1632, fact1633, fact1635, fact1637, fact1639⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises472 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.ScatteredOmegaOneInterval))) = (fun i ↦
    (134220928 : Nat).testBit i.val) :=
  Core.mk_realises 134220928 (dec_false fact1596) (dec_false fact1597) (dec_false fact1601)
    (dec_false fact1602) (dec_false fact1603) (dec_false fact1605) (dec_false fact1607) (dec_true
    fact1609) (dec_false fact1611) (dec_false fact1613) (dec_true fact1615) (dec_true fact1599)
    (dec_false fact1600) (dec_false fact1617) (dec_false fact1619) (dec_false fact1620) (dec_false
    fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false fact1624) (dec_false fact1625)
    (dec_false fact1626) (dec_false fact1627) (dec_false fact1628) (dec_false fact1631) (dec_false
    fact1632) (dec_false fact1633) (dec_true fact1635) (dec_false fact1637) (dec_false fact1639)

/-- Existence of the indicated topological profile. -/
theorem existsRow472 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134220928 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.ScatteredOmegaOneInterval))), inferInstance, realises472⟩
-- 000000011011010000000000000100: wedge( sierpinski-circle, indiscrete-tail-blowup( wedge(
--   long-circle, long-line)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness550 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) := ⟨fact1641, fact1642,
    fact1643, fact1644, fact1645, fact1648, fact1650, fact1651, fact1652, fact1653, fact1654,
    fact1655, fact1656, fact1657, fact1658, fact1659, fact1661, fact1662, fact1663, fact1664,
    fact1665, fact1666, fact1667, fact1668, fact1669, fact1670, fact1671, fact1672, fact1673,
    fact1674⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises550 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) = (fun i ↦ (134229376 : Nat).testBit i.val) :=
  Core.mk_realises 134229376 (dec_false fact1641) (dec_false fact1642) (dec_false fact1643)
    (dec_false fact1644) (dec_false fact1645) (dec_false fact1648) (dec_false fact1650) (dec_true
    fact1651) (dec_true fact1652) (dec_false fact1653) (dec_true fact1654) (dec_true fact1655)
    (dec_false fact1656) (dec_true fact1657) (dec_false fact1658) (dec_false fact1659) (dec_false
    fact1661) (dec_false fact1662) (dec_false fact1663) (dec_false fact1664) (dec_false fact1665)
    (dec_false fact1666) (dec_false fact1667) (dec_false fact1668) (dec_false fact1669) (dec_false
    fact1670) (dec_false fact1671) (dec_true fact1672) (dec_false fact1673) (dec_false fact1674)

/-- Existence of the indicated topological profile. -/
theorem existsRow550 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229376 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))), inferInstance, realises550⟩
-- 000000011011110000000000000100: wedge( sierpinski-circle, indiscrete-loop-blowup( wedge(
--   long-circle, long-line)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness569 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))))) := ⟨fact1676, fact1677,
    fact1678, fact1679, fact1680, fact1681, fact1682, fact1683, fact1684, fact1685, fact1686,
    fact1687, fact1688, fact1689, fact1690, fact1691, fact1692, fact1693, fact1694, fact1695,
    fact1696, fact1697, fact1698, fact1699, fact1700, fact1701, fact1702, fact1703, fact1704,
    fact1705⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises569 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) = (fun i ↦ (134233472 : Nat).testBit i.val) :=
  Core.mk_realises 134233472 (dec_false fact1676) (dec_false fact1677) (dec_false fact1678)
    (dec_false fact1679) (dec_false fact1680) (dec_false fact1681) (dec_false fact1682) (dec_true
    fact1683) (dec_true fact1684) (dec_false fact1685) (dec_true fact1686) (dec_true fact1687)
    (dec_true fact1688) (dec_true fact1689) (dec_false fact1690) (dec_false fact1691) (dec_false
    fact1692) (dec_false fact1693) (dec_false fact1694) (dec_false fact1695) (dec_false fact1696)
    (dec_false fact1697) (dec_false fact1698) (dec_false fact1699) (dec_false fact1700) (dec_false
    fact1701) (dec_false fact1702) (dec_true fact1703) (dec_false fact1704) (dec_false fact1705)

/-- Existence of the indicated topological profile. -/
theorem existsRow569 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233472 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))), inferInstance, realises569⟩
-- 100000011011011000000000000100: wedge(long-line, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness596 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (Prop)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)))) := ⟨fact1706,
    fact1707, fact1708, fact1709, fact1710, fact1711, fact1712, fact1713, fact1714, fact1715,
    fact1716, fact1717, fact1718, fact1719, fact1720, fact1721, fact1723, fact1724, fact1722,
    fact1725, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731, fact1732, fact1733,
    fact1734, fact1735⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises596 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (Prop)) = (fun i ↦ (134245761 : Nat).testBit i.val) :=
  Core.mk_realises 134245761 (dec_true fact1706) (dec_false fact1707) (dec_false fact1708)
    (dec_false fact1709) (dec_false fact1710) (dec_false fact1711) (dec_false fact1712) (dec_true
    fact1713) (dec_true fact1714) (dec_false fact1715) (dec_true fact1716) (dec_true fact1717)
    (dec_false fact1718) (dec_true fact1719) (dec_true fact1720) (dec_false fact1721) (dec_false
    fact1723) (dec_false fact1724) (dec_false fact1722) (dec_false fact1725) (dec_false fact1726)
    (dec_false fact1727) (dec_false fact1728) (dec_false fact1729) (dec_false fact1730) (dec_false
    fact1731) (dec_false fact1732) (dec_true fact1733) (dec_false fact1734) (dec_false fact1735)

/-- Existence of the indicated topological profile. -/
theorem existsRow596 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245761 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine) (Prop)), inferInstance,
    realises596⟩
-- 000000011011111000000000000100: indiscrete-loop-blowup(wedge(sierpinski-circle, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness607 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))))) := ⟨fact1737, fact1738,
    fact1744, fact1745, fact1746, fact1743, fact1748, fact1750, fact1752, fact1754, fact1756,
    fact1758, fact1760, fact1762, fact1764, fact1765, fact1766, fact1767, fact1768, fact1769,
    fact1770, fact1771, fact1772, fact1773, fact1774, fact1775, fact1776, fact1778, fact1780,
    fact1782⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises607 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))) = (fun i ↦ (134249856 : Nat).testBit i.val) :=
  Core.mk_realises 134249856 (dec_false fact1737) (dec_false fact1738) (dec_false fact1744)
    (dec_false fact1745) (dec_false fact1746) (dec_false fact1743) (dec_false fact1748) (dec_true
    fact1750) (dec_true fact1752) (dec_false fact1754) (dec_true fact1756) (dec_true fact1758)
    (dec_true fact1760) (dec_true fact1762) (dec_true fact1764) (dec_false fact1765) (dec_false
    fact1766) (dec_false fact1767) (dec_false fact1768) (dec_false fact1769) (dec_false fact1770)
    (dec_false fact1771) (dec_false fact1772) (dec_false fact1773) (dec_false fact1774) (dec_false
    fact1775) (dec_false fact1776) (dec_true fact1778) (dec_false fact1780) (dec_false fact1782)

/-- Existence of the indicated topological profile. -/
theorem existsRow607 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249856 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))), inferInstance,
    realises607⟩
-- 100000011011111000000000000100: wedge(sierpinski-circle, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness608 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)))) := ⟨fact1783, fact1784, fact1786, fact1788, fact1790, fact1742,
    fact1747, fact1749, fact1751, fact1753, fact1755, fact1757, fact1759, fact1761, fact1763,
    fact1791, fact1793, fact1794, fact1795, fact1796, fact1797, fact1798, fact1799, fact1800,
    fact1801, fact1802, fact1803, fact1777, fact1779, fact1781⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises608 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.LongLine)) = (fun i ↦ (134249857 :
    Nat).testBit i.val) :=
  Core.mk_realises 134249857 (dec_true fact1783) (dec_false fact1784) (dec_false fact1786)
    (dec_false fact1788) (dec_false fact1790) (dec_false fact1742) (dec_false fact1747) (dec_true
    fact1749) (dec_true fact1751) (dec_false fact1753) (dec_true fact1755) (dec_true fact1757)
    (dec_true fact1759) (dec_true fact1761) (dec_true fact1763) (dec_false fact1791) (dec_false
    fact1793) (dec_false fact1794) (dec_false fact1795) (dec_false fact1796) (dec_false fact1797)
    (dec_false fact1798) (dec_false fact1799) (dec_false fact1800) (dec_false fact1801) (dec_false
    fact1802) (dec_false fact1803) (dec_true fact1777) (dec_false fact1779) (dec_false fact1781)

/-- Existence of the indicated topological profile. -/
theorem existsRow608 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249857 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.LongLine)), inferInstance, realises608⟩
-- 111000000000011100000000000100: sum(unit-interval, split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness614 : (T0Space ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T2Space ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(RegularSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompletelyNormalSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(PreconnectedSpace ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (LocallyConnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (LocallyPathConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(CompactSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact1804, fact1805, fact1806,
    fact1807, fact1808, fact1809, fact1811, fact1814, fact1816, fact1818, fact1819, fact1820,
    fact1821, fact1822, fact1823, fact1824, fact1825, fact1831, fact1832, fact1830, fact1834,
    fact1835, fact1837, fact1839, fact1840, fact1843, fact1845, fact1847, fact1850, fact1852⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises614 : Core.studyRow ((unitInterval) ⊕
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i ↦ (134275079 : Nat).testBit
    i.val) :=
  Core.mk_realises 134275079 (dec_true fact1804) (dec_true fact1805) (dec_true fact1806) (dec_false
    fact1807) (dec_false fact1808) (dec_false fact1809) (dec_false fact1811) (dec_false fact1814)
    (dec_false fact1816) (dec_false fact1818) (dec_false fact1819) (dec_false fact1820) (dec_false
    fact1821) (dec_true fact1822) (dec_true fact1823) (dec_true fact1824) (dec_false fact1825)
    (dec_false fact1831) (dec_false fact1832) (dec_false fact1830) (dec_false fact1834) (dec_false
    fact1835) (dec_false fact1837) (dec_false fact1839) (dec_false fact1840) (dec_false fact1843)
    (dec_false fact1845) (dec_true fact1847) (dec_false fact1850) (dec_false fact1852)

/-- Existence of the indicated topological profile. -/
theorem existsRow614 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275079 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (TopologyByExample.SplitOriginHewittCorkscrew.Space)), inferInstance,
    realises614⟩
-- 111000000011111100000000000100: uniform-cone(split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness638 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (T2Space (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact1853, fact1854, fact1855,
    fact1856, fact1857, fact1858, fact1859, fact1860, fact1861, fact1862, fact1864, fact1863,
    fact1865, fact1866, fact1867, fact1868, fact1869, fact1870, fact1871, fact1874, fact1875,
    fact1876, fact1877, fact1878, fact1873, fact1872, fact1879, fact1880, fact1881, fact1882⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises638 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i ↦ (134282247 : Nat).testBit
    i.val) :=
  Core.mk_realises 134282247 (dec_true fact1853) (dec_true fact1854) (dec_true fact1855) (dec_false
    fact1856) (dec_false fact1857) (dec_false fact1858) (dec_false fact1859) (dec_false fact1860)
    (dec_false fact1861) (dec_false fact1862) (dec_true fact1864) (dec_true fact1863) (dec_true
    fact1865) (dec_true fact1866) (dec_true fact1867) (dec_true fact1868) (dec_false fact1869)
    (dec_false fact1870) (dec_false fact1871) (dec_false fact1874) (dec_false fact1875) (dec_false
    fact1876) (dec_false fact1877) (dec_false fact1878) (dec_false fact1873) (dec_false fact1872)
    (dec_false fact1879) (dec_true fact1880) (dec_false fact1881) (dec_false fact1882)

/-- Existence of the indicated topological profile. -/
theorem existsRow638 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282247 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.SplitOriginHewittCorkscrew.Space)),
    inferInstance, realises638⟩
-- 111000000011100000100000000100: wedge(hewitt-condensed-comb, split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness677 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact904, fact906, fact908, fact910,
    fact1883, fact914, fact1884, fact1885, fact1886, fact1887, fact920, fact922, fact924, fact926,
    fact928, fact930, fact932, fact933, fact937, fact1888, fact1889, fact1890, fact1891, fact1892,
    fact1893, fact1894, fact1895, fact1896, fact1897, fact1898⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises677 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedComb) (TopologyByExample.SplitOriginHewittCorkscrew.Space)) =
    (fun i ↦ (134487047 : Nat).testBit i.val) :=
  Core.mk_realises 134487047 (dec_true fact904) (dec_true fact906) (dec_true fact908) (dec_false
    fact910) (dec_false fact1883) (dec_false fact914) (dec_false fact1884) (dec_false fact1885)
    (dec_false fact1886) (dec_false fact1887) (dec_true fact920) (dec_true fact922) (dec_true
    fact924) (dec_false fact926) (dec_false fact928) (dec_false fact930) (dec_false fact932)
    (dec_false fact933) (dec_true fact937) (dec_false fact1888) (dec_false fact1889) (dec_false
    fact1890) (dec_false fact1891) (dec_false fact1892) (dec_false fact1893) (dec_false fact1894)
    (dec_false fact1895) (dec_true fact1896) (dec_false fact1897) (dec_false fact1898)

/-- Existence of the indicated topological profile. -/
theorem existsRow677 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487047 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)), inferInstance, realises677⟩
-- 111000000011110000100000000100: wedge( hewitt-condensed-bernstein-cone,
--   split-origin-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness703 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)))) := ⟨fact951, fact953, fact955, fact957,
    fact959, fact961, fact963, fact965, fact967, fact969, fact971, fact973, fact975, fact977,
    fact979, fact981, fact1899, fact1900, fact987, fact983, fact989, fact991, fact993, fact995,
    fact997, fact999, fact1001, fact1901, fact1004, fact1006⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises703 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)) = (fun i ↦ (134495239 : Nat).testBit
    i.val) :=
  Core.mk_realises 134495239 (dec_true fact951) (dec_true fact953) (dec_true fact955) (dec_false
    fact957) (dec_false fact959) (dec_false fact961) (dec_false fact963) (dec_false fact965)
    (dec_false fact967) (dec_false fact969) (dec_true fact971) (dec_true fact973) (dec_true
    fact975) (dec_true fact977) (dec_false fact979) (dec_false fact981) (dec_false fact1899)
    (dec_false fact1900) (dec_true fact987) (dec_false fact983) (dec_false fact989) (dec_false
    fact991) (dec_false fact993) (dec_false fact995) (dec_false fact997) (dec_false fact999)
    (dec_false fact1001) (dec_true fact1901) (dec_false fact1004) (dec_false fact1006)

/-- Existence of the indicated topological profile. -/
theorem existsRow703 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495239 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.SplitOriginHewittCorkscrew.Space)), inferInstance, realises703⟩
-- 111000000011111100100000000100: split-origin-hewitt-corkscrew

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness733 : (T0Space TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (T1Space
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (T2Space
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (¬(T25Space
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(RegularSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(NormalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (PreconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (LocallyConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (LocallyPathConnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.SplitOriginHewittCorkscrew.Space)
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space) ∧ (¬(CompactSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.SplitOriginHewittCorkscrew.Space)) := ⟨fact799, fact798, fact797, fact803,
    fact805, fact913, fact1810, fact1813, fact1815, fact1817, fact879, fact881, fact883, fact818,
    fact817, fact821, fact1902, fact1903, fact878, fact1829, fact1833, fact1826, fact1836,
    fact1838, fact1828, fact1842, fact1844, fact1846, fact1849, fact1851⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises733 : Core.studyRow (TopologyByExample.SplitOriginHewittCorkscrew.Space) = (fun i
    ↦ (134544391 : Nat).testBit i.val) :=
  Core.mk_realises 134544391 (dec_true fact799) (dec_true fact798) (dec_true fact797) (dec_false
    fact803) (dec_false fact805) (dec_false fact913) (dec_false fact1810) (dec_false fact1813)
    (dec_false fact1815) (dec_false fact1817) (dec_true fact879) (dec_true fact881) (dec_true
    fact883) (dec_true fact818) (dec_true fact817) (dec_true fact821) (dec_false fact1902)
    (dec_false fact1903) (dec_true fact878) (dec_false fact1829) (dec_false fact1833) (dec_false
    fact1826) (dec_false fact1836) (dec_false fact1838) (dec_false fact1828) (dec_false fact1842)
    (dec_false fact1844) (dec_true fact1846) (dec_false fact1849) (dec_false fact1851)

/-- Existence of the indicated topological profile. -/
theorem existsRow733 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544391 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SplitOriginHewittCorkscrew.Space), inferInstance, realises733⟩
-- 111100000010000000010000000100: pathless-cone(scott-arens-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness755 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧ (¬(RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare))))
    ∧ (PreconnectedSpace (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)))) := ⟨fact1904, fact1905,
    fact1906, fact1907, fact1908, fact1909, fact1910, fact1914, fact1916, fact1918, fact1919,
    fact1923, fact1924, fact1927, fact1928, fact1929, fact1921, fact1930, fact1933, fact1920,
    fact1938, fact1939, fact1940, fact1941, fact1937, fact1942, fact1943, fact1946, fact1947,
    fact1948⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises755 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.ScottArensSquare)) = (fun i ↦ (134743055 : Nat).testBit i.val) :=
  Core.mk_realises 134743055 (dec_true fact1904) (dec_true fact1905) (dec_true fact1906) (dec_true
    fact1907) (dec_false fact1908) (dec_false fact1909) (dec_false fact1910) (dec_false fact1914)
    (dec_false fact1916) (dec_false fact1918) (dec_true fact1919) (dec_false fact1923) (dec_false
    fact1924) (dec_false fact1927) (dec_false fact1928) (dec_false fact1929) (dec_false fact1921)
    (dec_false fact1930) (dec_false fact1933) (dec_true fact1920) (dec_false fact1938) (dec_false
    fact1939) (dec_false fact1940) (dec_false fact1941) (dec_false fact1937) (dec_false fact1942)
    (dec_false fact1943) (dec_true fact1946) (dec_false fact1947) (dec_false fact1948)

/-- Existence of the indicated topological profile. -/
theorem existsRow755 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743055 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.ScottArensSquare)), inferInstance,
    realises755⟩
-- 111100000000000000011000000100: scott-arens-square

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness822 : (T0Space TopologyByExample.ScottArensSquare) ∧ (T1Space
    TopologyByExample.ScottArensSquare) ∧ (T2Space TopologyByExample.ScottArensSquare) ∧ (T25Space
    TopologyByExample.ScottArensSquare) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(RegularSpace TopologyByExample.ScottArensSquare)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.ScottArensSquare)) ∧ (¬(NormalSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(PreconnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScottArensSquare)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ScottArensSquare) ∧ (TotallyDisconnectedSpace
    TopologyByExample.ScottArensSquare) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.ScottArensSquare)) ∧ (¬(DiscreteTopology TopologyByExample.ScottArensSquare))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.ScottArensSquare)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.ScottArensSquare)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.ScottArensSquare) ∧
    (¬(CompactSpace TopologyByExample.ScottArensSquare)) ∧ (¬(ParacompactSpace
    TopologyByExample.ScottArensSquare)) := ⟨fact1201, fact1200, fact1205, fact1204, fact1208,
    fact1214, fact1216, fact1222, fact1915, fact1917, fact1950, fact1953, fact1954, fact1926,
    fact1955, fact1957, fact1958, fact1959, fact1949, fact1236, fact1199, fact1220, fact1221,
    fact1960, fact1925, fact1213, fact1961, fact1945, fact1935, fact1912⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises822 : Core.studyRow (TopologyByExample.ScottArensSquare) = (fun i ↦ (135790607 :
    Nat).testBit i.val) :=
  Core.mk_realises 135790607 (dec_true fact1201) (dec_true fact1200) (dec_true fact1205) (dec_true
    fact1204) (dec_false fact1208) (dec_false fact1214) (dec_false fact1216) (dec_false fact1222)
    (dec_false fact1915) (dec_false fact1917) (dec_false fact1950) (dec_false fact1953) (dec_false
    fact1954) (dec_false fact1926) (dec_false fact1955) (dec_false fact1957) (dec_false fact1958)
    (dec_false fact1959) (dec_false fact1949) (dec_true fact1236) (dec_true fact1199) (dec_false
    fact1220) (dec_false fact1221) (dec_false fact1960) (dec_false fact1925) (dec_false fact1213)
    (dec_false fact1961) (dec_true fact1945) (dec_false fact1935) (dec_false fact1912)

/-- Existence of the indicated topological profile. -/
theorem existsRow822 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790607 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ScottArensSquare), inferInstance, realises822⟩
-- 100000010000000000000001000100: sum(scattered-omega-one-interval, scattered-omega-one-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness845 : (T0Space ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(T1Space
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T2Space
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.ScatteredOmegaOneInterval)
    ⊕ (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (NormalSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.ScatteredOmegaOneInterval)
    ⊕ (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(CompactSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)))) := ⟨fact1962, fact1963, fact1965, fact1967,
    fact1969, fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1976, fact1977,
    fact1978, fact1979, fact1981, fact1982, fact1983, fact1984, fact1986, fact1987, fact1989,
    fact1990, fact1991, fact1993, fact1995, fact1997, fact1998, fact1999, fact2000⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises845 : Core.studyRow ((TopologyByExample.ScatteredOmegaOneInterval) ⊕
    (TopologyByExample.ScatteredOmegaOneInterval)) = (fun i ↦ (142606465 : Nat).testBit i.val) :=
  Core.mk_realises 142606465 (dec_true fact1962) (dec_false fact1963) (dec_false fact1965)
    (dec_false fact1967) (dec_false fact1969) (dec_false fact1970) (dec_false fact1971) (dec_true
    fact1972) (dec_false fact1973) (dec_false fact1974) (dec_false fact1975) (dec_false fact1976)
    (dec_false fact1977) (dec_false fact1978) (dec_false fact1979) (dec_false fact1981) (dec_false
    fact1982) (dec_false fact1983) (dec_false fact1984) (dec_false fact1986) (dec_false fact1987)
    (dec_false fact1989) (dec_false fact1990) (dec_true fact1991) (dec_false fact1993) (dec_false
    fact1995) (dec_false fact1997) (dec_true fact1998) (dec_false fact1999) (dec_false fact2000)

/-- Existence of the indicated topological profile. -/
theorem existsRow845 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142606465 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.ScatteredOmegaOneInterval) ⊕ (TopologyByExample.ScatteredOmegaOneInterval)),
    inferInstance, realises845⟩
-- 100000000010000000000001000100: product(khalimsky-omega-one, scattered-omega-one-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness847 : (T0Space ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(T2Space ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (PreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (¬(CompactSpace ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)))) :=
    ⟨fact2001, fact2003, fact2004, fact2005, fact2006, fact2007, fact2008, fact2009, fact2010,
    fact2011, fact2012, fact2013, fact2014, fact2015, fact2016, fact2017, fact2018, fact2019,
    fact2020, fact2021, fact2022, fact2023, fact2024, fact2025, fact2026, fact2027, fact2028,
    fact2029, fact2030, fact2031⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises847 : Core.studyRow ((TopologyByExample.KhalimskyOmegaOne) ×
    (TopologyByExample.ScatteredOmegaOneInterval)) = (fun i ↦ (142607361 : Nat).testBit i.val) :=
  Core.mk_realises 142607361 (dec_true fact2001) (dec_false fact2003) (dec_false fact2004)
    (dec_false fact2005) (dec_false fact2006) (dec_false fact2007) (dec_false fact2008) (dec_false
    fact2009) (dec_false fact2010) (dec_false fact2011) (dec_true fact2012) (dec_false fact2013)
    (dec_false fact2014) (dec_false fact2015) (dec_false fact2016) (dec_false fact2017) (dec_false
    fact2018) (dec_false fact2019) (dec_false fact2020) (dec_false fact2021) (dec_false fact2022)
    (dec_false fact2023) (dec_false fact2024) (dec_true fact2025) (dec_false fact2026) (dec_false
    fact2027) (dec_false fact2028) (dec_true fact2029) (dec_false fact2030) (dec_false fact2031)

/-- Existence of the indicated topological profile. -/
theorem existsRow847 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142607361 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyOmegaOne) × (TopologyByExample.ScatteredOmegaOneInterval)),
    inferInstance, realises847⟩
-- 100000010010000000000001000100: scattered-omega-one-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness848 : (T0Space TopologyByExample.ScatteredOmegaOneInterval) ∧ (¬(T1Space
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(T2Space
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(T25Space
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(RegularSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (NormalSpace
    TopologyByExample.ScatteredOmegaOneInterval) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (PreconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.ScatteredOmegaOneInterval))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.ScatteredOmegaOneInterval) ∧
    (¬(DiscreteTopology TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.ScatteredOmegaOneInterval) ∧
    (¬(CompactSpace TopologyByExample.ScatteredOmegaOneInterval)) ∧ (¬(ParacompactSpace
    TopologyByExample.ScatteredOmegaOneInterval)) := ⟨fact1547, fact1552, fact1964, fact1966,
    fact1968, fact1554, fact1556, fact1558, fact1562, fact1564, fact1548, fact1568, fact2032,
    fact1571, fact1573, fact1980, fact1549, fact2033, fact1567, fact1985, fact1551, fact1988,
    fact1584, fact1546, fact1992, fact1994, fact1996, fact1590, fact1582, fact1593⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises848 : Core.studyRow (TopologyByExample.ScatteredOmegaOneInterval) = (fun i ↦
    (142607489 : Nat).testBit i.val) :=
  Core.mk_realises 142607489 (dec_true fact1547) (dec_false fact1552) (dec_false fact1964)
    (dec_false fact1966) (dec_false fact1968) (dec_false fact1554) (dec_false fact1556) (dec_true
    fact1558) (dec_false fact1562) (dec_false fact1564) (dec_true fact1548) (dec_false fact1568)
    (dec_false fact2032) (dec_false fact1571) (dec_false fact1573) (dec_false fact1980) (dec_false
    fact1549) (dec_false fact2033) (dec_false fact1567) (dec_false fact1985) (dec_false fact1551)
    (dec_false fact1988) (dec_false fact1584) (dec_true fact1546) (dec_false fact1992) (dec_false
    fact1994) (dec_false fact1996) (dec_true fact1590) (dec_false fact1582) (dec_false fact1593)

/-- Existence of the indicated topological profile. -/
theorem existsRow848 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142607489 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ScatteredOmegaOneInterval), inferInstance, realises848⟩
-- 100000000011011000100001000100: closed-extension(scattered-omega-one-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness861 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)))) :=
    ⟨fact2034, fact2035, fact2036, fact2037, fact2038, fact2039, fact2040, fact2045, fact2048,
    fact2049, fact2051, fact2050, fact2052, fact2054, fact2053, fact2055, fact2056, fact2057,
    fact2042, fact2058, fact2059, fact2060, fact2061, fact2062, fact2063, fact2064, fact2065,
    fact2068, fact2069, fact2070⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises861 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.ScatteredOmegaOneInterval)) = (fun i ↦ (142896129 : Nat).testBit i.val) :=
  Core.mk_realises 142896129 (dec_true fact2034) (dec_false fact2035) (dec_false fact2036)
    (dec_false fact2037) (dec_false fact2038) (dec_false fact2039) (dec_false fact2040) (dec_false
    fact2045) (dec_false fact2048) (dec_false fact2049) (dec_true fact2051) (dec_true fact2050)
    (dec_false fact2052) (dec_true fact2054) (dec_true fact2053) (dec_false fact2055) (dec_false
    fact2056) (dec_false fact2057) (dec_true fact2042) (dec_false fact2058) (dec_false fact2059)
    (dec_false fact2060) (dec_false fact2061) (dec_true fact2062) (dec_false fact2063) (dec_false
    fact2064) (dec_false fact2065) (dec_true fact2068) (dec_false fact2069) (dec_false fact2070)

/-- Existence of the indicated topological profile. -/
theorem existsRow861 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142896129 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.ScatteredOmegaOneInterval)),
    inferInstance, realises861⟩
-- 111111110000000000011001000100: sum( stationary-graph-double-quotient,
--   one-point-compactification( mad-psi-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness873 : (T0Space ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (T1Space ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace)))) ∧ (T2Space
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))
    ∧ (T25Space ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))
    ∧ (RegularSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))
    ∧ (NormalSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(LocallyConnectedSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.StationaryGraph.SpaceNotTS)
    ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))
    ∧ (TotallyDisconnectedSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))
    ∧ (¬(DiscreteTopology ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.StationaryGraph.SpaceNotTS)
    ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))))
    ∧ (¬(ParacompactSpace ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) := ⟨fact2071, fact2072, fact2073, fact2074, fact2075,
    fact2076, fact2077, fact2078, fact2079, fact2080, fact2083, fact2086, fact2087, fact2088,
    fact2089, fact2090, fact2091, fact2092, fact2085, fact2093, fact2081, fact2094, fact2095,
    fact2084, fact2082, fact2096, fact2097, fact2099, fact2100, fact2101⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises873 : Core.studyRow ((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))) = (fun i ↦ (144179455 : Nat).testBit i.val) :=
  Core.mk_realises 144179455 (dec_true fact2071) (dec_true fact2072) (dec_true fact2073) (dec_true
    fact2074) (dec_true fact2075) (dec_true fact2076) (dec_true fact2077) (dec_true fact2078)
    (dec_false fact2079) (dec_false fact2080) (dec_false fact2083) (dec_false fact2086) (dec_false
    fact2087) (dec_false fact2088) (dec_false fact2089) (dec_false fact2090) (dec_false fact2091)
    (dec_false fact2092) (dec_false fact2085) (dec_true fact2093) (dec_true fact2081) (dec_false
    fact2094) (dec_false fact2095) (dec_true fact2084) (dec_false fact2082) (dec_false fact2096)
    (dec_false fact2097) (dec_true fact2099) (dec_false fact2100) (dec_false fact2101)

/-- Existence of the indicated topological profile. -/
theorem existsRow873 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179455 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.StationaryGraph.SpaceNotTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))),
    inferInstance, realises873⟩
-- 111111100000000000011101000100: sum(mad-psi-space, solomon-repeated-isolated-levels)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness876 : (T0Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (T1Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (T2Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (T25Space ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space))) ∧ (RegularSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space))) ∧
    (CompletelyRegularSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (¬(NormalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space))) ∧
    (TotallySeparatedSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space))) ∧ (¬(CompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)))) := ⟨fact2104,
    fact2107, fact2108, fact2111, fact2113, fact2116, fact2117, fact2118, fact2119, fact2120,
    fact2123, fact2124, fact2125, fact2126, fact2127, fact2128, fact2129, fact2130, fact2131,
    fact2134, fact2135, fact2136, fact2138, fact2139, fact2140, fact2141, fact2142, fact2144,
    fact2145, fact2146⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises876 : Core.studyRow ((TopologyByExample.MADPsiSpace) ⊕
    (TopologyByExample.SolomonVariant.Space)) = (fun i ↦ (146276479 : Nat).testBit i.val) :=
  Core.mk_realises 146276479 (dec_true fact2104) (dec_true fact2107) (dec_true fact2108) (dec_true
    fact2111) (dec_true fact2113) (dec_true fact2116) (dec_true fact2117) (dec_false fact2118)
    (dec_false fact2119) (dec_false fact2120) (dec_false fact2123) (dec_false fact2124) (dec_false
    fact2125) (dec_false fact2126) (dec_false fact2127) (dec_false fact2128) (dec_false fact2129)
    (dec_false fact2130) (dec_false fact2131) (dec_true fact2134) (dec_true fact2135) (dec_true
    fact2136) (dec_false fact2138) (dec_true fact2139) (dec_false fact2140) (dec_false fact2141)
    (dec_false fact2142) (dec_true fact2144) (dec_false fact2145) (dec_false fact2146)

/-- Existence of the indicated topological profile. -/
theorem existsRow876 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (146276479 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MADPsiSpace) ⊕ (TopologyByExample.SolomonVariant.Space)), inferInstance,
    realises876⟩
-- 000000011000010000000000000101: sum( sierpinski-space, indiscrete-loop-blowup(
--   bernstein-connected-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness938 : (¬(T0Space ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T1Space ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(T2Space ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(T25Space ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(RegularSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(CompletelyRegularSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (NormalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (CompletelyNormalSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(PerfectlyNormalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(PreconnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Prop)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (LocallyConnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Prop)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TotallyDisconnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TotallySeparatedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(ZeroDimensionalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologyByExample.ScatteredSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(DiscreteTopology ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompactSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))))) ∧
    (ParacompactSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier)))) := ⟨fact2147, fact2148, fact2149, fact2150,
    fact2151, fact2152, fact2153, fact2154, fact2155, fact2156, fact2159, fact2160, fact2161,
    fact2162, fact2163, fact2164, fact2165, fact2166, fact2167, fact2168, fact2169, fact2170,
    fact2171, fact2172, fact2173, fact2174, fact2175, fact2176, fact2177, fact2178⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises938 : Core.studyRow ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.BernsteinPlane.carrier))) = (fun i ↦ (671097216 : Nat).testBit i.val) :=
  Core.mk_realises 671097216 (dec_false fact2147) (dec_false fact2148) (dec_false fact2149)
    (dec_false fact2150) (dec_false fact2151) (dec_false fact2152) (dec_false fact2153) (dec_true
    fact2154) (dec_true fact2155) (dec_false fact2156) (dec_false fact2159) (dec_false fact2160)
    (dec_false fact2161) (dec_true fact2162) (dec_false fact2163) (dec_false fact2164) (dec_false
    fact2165) (dec_false fact2166) (dec_false fact2167) (dec_false fact2168) (dec_false fact2169)
    (dec_false fact2170) (dec_false fact2171) (dec_false fact2172) (dec_false fact2173) (dec_false
    fact2174) (dec_false fact2175) (dec_true fact2176) (dec_false fact2177) (dec_true fact2178)

/-- Existence of the indicated topological profile. -/
theorem existsRow938 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097216 : Nat).testBit i.val) :=
  ⟨((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.BernsteinPlane.carrier))),
    inferInstance, realises938⟩
-- 100000011000010000000000000101: sum(bernstein-connected-set, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness939 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) ∧ (¬(T1Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧ (¬(T2Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧ (¬(T25Space
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (¬(RegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (NormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (Prop)))) ∧ (LocallyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (Prop)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) ∧ (¬(CompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)))) ∧ (ParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop))) := ⟨fact2179, fact2180, fact2181,
    fact2182, fact2183, fact2184, fact2185, fact2186, fact2187, fact2188, fact2190, fact2191,
    fact2192, fact2193, fact2194, fact2195, fact2196, fact2197, fact2198, fact2199, fact2200,
    fact2201, fact2202, fact2203, fact2204, fact2205, fact2206, fact2207, fact2208, fact2209⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises939 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)) = (fun i
    ↦ (671097217 : Nat).testBit i.val) :=
  Core.mk_realises 671097217 (dec_true fact2179) (dec_false fact2180) (dec_false fact2181)
    (dec_false fact2182) (dec_false fact2183) (dec_false fact2184) (dec_false fact2185) (dec_true
    fact2186) (dec_true fact2187) (dec_false fact2188) (dec_false fact2190) (dec_false fact2191)
    (dec_false fact2192) (dec_true fact2193) (dec_false fact2194) (dec_false fact2195) (dec_false
    fact2196) (dec_false fact2197) (dec_false fact2198) (dec_false fact2199) (dec_false fact2200)
    (dec_false fact2201) (dec_false fact2202) (dec_false fact2203) (dec_false fact2204) (dec_false
    fact2205) (dec_false fact2206) (dec_true fact2207) (dec_false fact2208) (dec_true fact2209)

/-- Existence of the indicated topological profile. -/
theorem existsRow939 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097217 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (Prop)), inferInstance, realises939⟩
-- 000000011000011000000000000101: sum(double-pointed-reals, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness986 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(T1Space ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(RegularSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(CompletelyRegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (NormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))) ∧
    (CompletelyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (LocallyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))) ∧ (LocallyPathConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Prop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(ZeroDimensionalSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop))) ∧
    (¬(CompactSpace ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (ParacompactSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (Prop))) := ⟨fact2210, fact2211, fact2212, fact2213, fact2214, fact2215, fact2216,
    fact2217, fact2218, fact2219, fact2222, fact2223, fact2224, fact2225, fact2226, fact2227,
    fact2228, fact2230, fact2231, fact2232, fact2233, fact2234, fact2235, fact2236, fact2237,
    fact2238, fact2239, fact2240, fact2241, fact2242⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises986 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕ (Prop)) = (fun i ↦ (671113600 :
    Nat).testBit i.val) :=
  Core.mk_realises 671113600 (dec_false fact2210) (dec_false fact2211) (dec_false fact2212)
    (dec_false fact2213) (dec_false fact2214) (dec_false fact2215) (dec_false fact2216) (dec_true
    fact2217) (dec_true fact2218) (dec_false fact2219) (dec_false fact2222) (dec_false fact2223)
    (dec_false fact2224) (dec_true fact2225) (dec_true fact2226) (dec_false fact2227) (dec_false
    fact2228) (dec_false fact2230) (dec_false fact2231) (dec_false fact2232) (dec_false fact2233)
    (dec_false fact2234) (dec_false fact2235) (dec_false fact2236) (dec_false fact2237) (dec_false
    fact2238) (dec_false fact2239) (dec_true fact2240) (dec_false fact2241) (dec_true fact2242)

/-- Existence of the indicated topological profile. -/
theorem existsRow986 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113600 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (Prop)), inferInstance, realises986⟩
-- 100000011000011000000000000101: sum(real-line, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness987 : (T0Space ((ℝ) ⊕ (Prop))) ∧ (¬(T1Space ((ℝ) ⊕ (Prop)))) ∧ (¬(T2Space ((ℝ) ⊕
    (Prop)))) ∧ (¬(T25Space ((ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ)
    ⊕ (Prop)))) ∧ (¬(RegularSpace ((ℝ) ⊕ (Prop)))) ∧ (¬(CompletelyRegularSpace ((ℝ) ⊕ (Prop)))) ∧
    (NormalSpace ((ℝ) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((ℝ) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace
    ((ℝ) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (Prop)))) ∧ (LocallyConnectedSpace ((ℝ) ⊕
    (Prop))) ∧ (LocallyPathConnectedSpace ((ℝ) ⊕ (Prop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((ℝ) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(ZeroDimensionalSpace ((ℝ) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕ (Prop))))
    ∧ (¬(DiscreteTopology ((ℝ) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ) ⊕ (Prop))) ∧ (¬(CompactSpace ((ℝ) ⊕ (Prop))))
    ∧ (ParacompactSpace ((ℝ) ⊕ (Prop))) := ⟨fact2243, fact2244, fact2245, fact2246, fact2247,
    fact2248, fact2249, fact2250, fact2251, fact2252, fact2253, fact2254, fact2255, fact2256,
    fact2257, fact2258, fact2259, fact2260, fact2261, fact2262, fact2263, fact2264, fact2265,
    fact2266, fact2267, fact2268, fact2269, fact2270, fact2271, fact2272⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises987 : Core.studyRow ((ℝ) ⊕ (Prop)) = (fun i ↦ (671113601 : Nat).testBit i.val) :=
  Core.mk_realises 671113601 (dec_true fact2243) (dec_false fact2244) (dec_false fact2245)
    (dec_false fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false fact2249) (dec_true
    fact2250) (dec_true fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false fact2254)
    (dec_false fact2255) (dec_true fact2256) (dec_true fact2257) (dec_false fact2258) (dec_false
    fact2259) (dec_false fact2260) (dec_false fact2261) (dec_false fact2262) (dec_false fact2263)
    (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_false fact2267) (dec_false
    fact2268) (dec_false fact2269) (dec_true fact2270) (dec_false fact2271) (dec_true fact2272)

/-- Existence of the indicated topological profile. -/
theorem existsRow987 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113601 : Nat).testBit i.val) :=
  ⟨((ℝ) ⊕ (Prop)), inferInstance, realises987⟩
-- 100000011011011000000000000101: wedge(real-line, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness997 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (Prop)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (Prop)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (Prop))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (Prop))) := ⟨fact2273, fact2274,
    fact2275, fact2276, fact2277, fact2278, fact2279, fact2280, fact2281, fact2282, fact2283,
    fact2284, fact2285, fact2286, fact2287, fact2288, fact2290, fact2291, fact2289, fact2292,
    fact2293, fact2294, fact2295, fact2296, fact2297, fact2298, fact2299, fact2300, fact2301,
    fact2302⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises997 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ) (Prop)) = (fun i ↦
    (671116673 : Nat).testBit i.val) :=
  Core.mk_realises 671116673 (dec_true fact2273) (dec_false fact2274) (dec_false fact2275)
    (dec_false fact2276) (dec_false fact2277) (dec_false fact2278) (dec_false fact2279) (dec_true
    fact2280) (dec_true fact2281) (dec_false fact2282) (dec_true fact2283) (dec_true fact2284)
    (dec_false fact2285) (dec_true fact2286) (dec_true fact2287) (dec_false fact2288) (dec_false
    fact2290) (dec_false fact2291) (dec_false fact2289) (dec_false fact2292) (dec_false fact2293)
    (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false fact2297) (dec_false
    fact2298) (dec_false fact2299) (dec_true fact2300) (dec_false fact2301) (dec_true fact2302)

/-- Existence of the indicated topological profile. -/
theorem existsRow997 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116673 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (Prop)), inferInstance, realises997⟩
-- 100000000011111000000000000101: wedge(cofinite-real-chain, sierpinski-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1001 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle))) := ⟨fact2303, fact2304, fact2305, fact2306, fact2307,
    fact2308, fact2309, fact2310, fact2311, fact2312, fact2313, fact2314, fact2315, fact2316,
    fact2317, fact2318, fact2319, fact2320, fact2321, fact2322, fact2323, fact2324, fact2325,
    fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1001 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.SierpinskiCircle)) = (fun i ↦
    (671120385 : Nat).testBit i.val) :=
  Core.mk_realises 671120385 (dec_true fact2303) (dec_false fact2304) (dec_false fact2305)
    (dec_false fact2306) (dec_false fact2307) (dec_false fact2308) (dec_false fact2309) (dec_false
    fact2310) (dec_false fact2311) (dec_false fact2312) (dec_true fact2313) (dec_true fact2314)
    (dec_true fact2315) (dec_true fact2316) (dec_true fact2317) (dec_false fact2318) (dec_false
    fact2319) (dec_false fact2320) (dec_false fact2321) (dec_false fact2322) (dec_false fact2323)
    (dec_false fact2324) (dec_false fact2325) (dec_false fact2326) (dec_false fact2327) (dec_false
    fact2328) (dec_false fact2329) (dec_true fact2330) (dec_false fact2331) (dec_true fact2332)

/-- Existence of the indicated topological profile. -/
theorem existsRow1001 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120385 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.SierpinskiCircle)), inferInstance, realises1001⟩
-- 100000011011111000000000000101: wedge(sierpinski-circle, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1007 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly))) := ⟨fact2333, fact2334,
    fact2335, fact2336, fact2337, fact2338, fact2339, fact2340, fact2341, fact2343, fact2344,
    fact2345, fact2346, fact2347, fact2348, fact2349, fact2350, fact2351, fact2352, fact2353,
    fact2354, fact2355, fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362,
    fact2363⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1007 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.Butterfly)) = (fun i ↦ (671120769 :
    Nat).testBit i.val) :=
  Core.mk_realises 671120769 (dec_true fact2333) (dec_false fact2334) (dec_false fact2335)
    (dec_false fact2336) (dec_false fact2337) (dec_false fact2338) (dec_false fact2339) (dec_true
    fact2340) (dec_true fact2341) (dec_false fact2343) (dec_true fact2344) (dec_true fact2345)
    (dec_true fact2346) (dec_true fact2347) (dec_true fact2348) (dec_false fact2349) (dec_false
    fact2350) (dec_false fact2351) (dec_false fact2352) (dec_false fact2353) (dec_false fact2354)
    (dec_false fact2355) (dec_false fact2356) (dec_false fact2357) (dec_false fact2358) (dec_false
    fact2359) (dec_false fact2360) (dec_true fact2361) (dec_false fact2362) (dec_true fact2363)

/-- Existence of the indicated topological profile. -/
theorem existsRow1007 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120769 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.Butterfly)), inferInstance, realises1007⟩
-- 100000011011000000000000000111: wedge(sierpinski-space, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1196 : (T0Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (Prop) (TopologyByExample.WarsawCircle))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)))
    := ⟨fact2364, fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371, fact2372,
    fact2373, fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2381, fact2383,
    fact2380, fact2384, fact2385, fact2386, fact2387, fact2388, fact2389, fact2390, fact2391,
    fact2392, fact2393, fact2394⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1196 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop)
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939527553 : Nat).testBit i.val) :=
  Core.mk_realises 939527553 (dec_true fact2364) (dec_false fact2365) (dec_false fact2366)
    (dec_false fact2367) (dec_false fact2368) (dec_false fact2369) (dec_false fact2370) (dec_true
    fact2371) (dec_true fact2372) (dec_false fact2373) (dec_true fact2374) (dec_true fact2375)
    (dec_false fact2376) (dec_false fact2377) (dec_false fact2378) (dec_false fact2379) (dec_false
    fact2381) (dec_false fact2383) (dec_false fact2380) (dec_false fact2384) (dec_false fact2385)
    (dec_false fact2386) (dec_false fact2387) (dec_false fact2388) (dec_false fact2389) (dec_false
    fact2390) (dec_false fact2391) (dec_true fact2392) (dec_true fact2393) (dec_true fact2394)

/-- Existence of the indicated topological profile. -/
theorem existsRow1196 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527553 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (TopologyByExample.WarsawCircle)), inferInstance,
    realises1196⟩
-- 000000011000010000000000000111: sum(sierpinski-space, indiscrete-loop-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1219 : (¬(T0Space ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T1Space ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T2Space ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(RegularSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (NormalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(PreconnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))))
    ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallySeparatedSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (CompactSpace ((Prop) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) := ⟨fact2395, fact2396, fact2397, fact2398, fact2399,
    fact2400, fact2401, fact2402, fact2403, fact2404, fact2406, fact2407, fact2408, fact2409,
    fact2410, fact2411, fact2412, fact2413, fact2414, fact2415, fact2416, fact2417, fact2418,
    fact2419, fact2420, fact2421, fact2422, fact2423, fact2424, fact2425⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1219 : Core.studyRow ((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (939532672 : Nat).testBit i.val) :=
  Core.mk_realises 939532672 (dec_false fact2395) (dec_false fact2396) (dec_false fact2397)
    (dec_false fact2398) (dec_false fact2399) (dec_false fact2400) (dec_false fact2401) (dec_true
    fact2402) (dec_true fact2403) (dec_false fact2404) (dec_false fact2406) (dec_false fact2407)
    (dec_false fact2408) (dec_true fact2409) (dec_false fact2410) (dec_false fact2411) (dec_false
    fact2412) (dec_false fact2413) (dec_false fact2414) (dec_false fact2415) (dec_false fact2416)
    (dec_false fact2417) (dec_false fact2418) (dec_false fact2419) (dec_false fact2420) (dec_false
    fact2421) (dec_false fact2422) (dec_true fact2423) (dec_true fact2424) (dec_true fact2425)

/-- Existence of the indicated topological profile. -/
theorem existsRow1219 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532672 : Nat).testBit i.val) :=
  ⟨((Prop) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))),
    inferInstance, realises1219⟩
-- 100000011000010000000000000111: sum(long-circle, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1220 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop))) ∧ (¬(T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(T25Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(CompletelyRegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (NormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (Prop))) ∧ (CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop))) ∧
    (ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop))) := ⟨fact2426, fact2427,
    fact2428, fact2429, fact2430, fact2431, fact2432, fact2433, fact2434, fact2435, fact2436,
    fact2437, fact2438, fact2439, fact2440, fact2441, fact2442, fact2443, fact2444, fact2445,
    fact2446, fact2447, fact2448, fact2449, fact2450, fact2451, fact2452, fact2453, fact2454,
    fact2455⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1220 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)) = (fun i
    ↦ (939532673 : Nat).testBit i.val) :=
  Core.mk_realises 939532673 (dec_true fact2426) (dec_false fact2427) (dec_false fact2428)
    (dec_false fact2429) (dec_false fact2430) (dec_false fact2431) (dec_false fact2432) (dec_true
    fact2433) (dec_true fact2434) (dec_false fact2435) (dec_false fact2436) (dec_false fact2437)
    (dec_false fact2438) (dec_true fact2439) (dec_false fact2440) (dec_false fact2441) (dec_false
    fact2442) (dec_false fact2443) (dec_false fact2444) (dec_false fact2445) (dec_false fact2446)
    (dec_false fact2447) (dec_false fact2448) (dec_false fact2449) (dec_false fact2450) (dec_false
    fact2451) (dec_false fact2452) (dec_true fact2453) (dec_true fact2454) (dec_true fact2455)

/-- Existence of the indicated topological profile. -/
theorem existsRow1220 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532673 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (Prop)), inferInstance, realises1220⟩
-- 100000011011010000000000000111: wedge(long-circle, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1241 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (Prop))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (Prop))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop))) :=
    ⟨fact2456, fact2457, fact2458, fact2459, fact2460, fact2461, fact2462, fact2463, fact2464,
    fact2465, fact2466, fact2467, fact2468, fact2469, fact2470, fact2471, fact2473, fact2474,
    fact2472, fact2475, fact2476, fact2477, fact2478, fact2479, fact2480, fact2481, fact2482,
    fact2483, fact2484, fact2485⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1241 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (Prop)) = (fun i ↦ (939535745 : Nat).testBit i.val) :=
  Core.mk_realises 939535745 (dec_true fact2456) (dec_false fact2457) (dec_false fact2458)
    (dec_false fact2459) (dec_false fact2460) (dec_false fact2461) (dec_false fact2462) (dec_true
    fact2463) (dec_true fact2464) (dec_false fact2465) (dec_true fact2466) (dec_true fact2467)
    (dec_false fact2468) (dec_true fact2469) (dec_false fact2470) (dec_false fact2471) (dec_false
    fact2473) (dec_false fact2474) (dec_false fact2472) (dec_false fact2475) (dec_false fact2476)
    (dec_false fact2477) (dec_false fact2478) (dec_false fact2479) (dec_false fact2480) (dec_false
    fact2481) (dec_false fact2482) (dec_true fact2483) (dec_true fact2484) (dec_true fact2485)

/-- Existence of the indicated topological profile. -/
theorem existsRow1241 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535745 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay) (Prop)),
    inferInstance, realises1241⟩
-- 000000011000011000000000000111: sum(indiscrete-pair, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1260 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(T1Space ((WithTopology
    Bool ⊤) ⊕ (Prop)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(T25Space
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (NormalSpace ((WithTopology Bool
    ⊤) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕ (Prop))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ⊕ (Prop))))
    ∧ (LocallyConnectedSpace ((WithTopology Bool ⊤) ⊕ (Prop))) ∧ (LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (Prop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool
    ⊤) ⊕ (Prop)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ⊕ (Prop))))
    ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤)
    ⊕ (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕ (Prop))) ∧
    (CompactSpace ((WithTopology Bool ⊤) ⊕ (Prop))) ∧ (ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (Prop))) := ⟨fact2486, fact2487, fact2488, fact2489, fact2490, fact2491, fact2492, fact2493,
    fact2494, fact2495, fact2496, fact2497, fact2498, fact2499, fact2500, fact2501, fact2502,
    fact2503, fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2511,
    fact2512, fact2513, fact2514, fact2515⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1260 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (Prop)) = (fun i ↦ (939549056 :
    Nat).testBit i.val) :=
  Core.mk_realises 939549056 (dec_false fact2486) (dec_false fact2487) (dec_false fact2488)
    (dec_false fact2489) (dec_false fact2490) (dec_false fact2491) (dec_false fact2492) (dec_true
    fact2493) (dec_true fact2494) (dec_false fact2495) (dec_false fact2496) (dec_false fact2497)
    (dec_false fact2498) (dec_true fact2499) (dec_true fact2500) (dec_false fact2501) (dec_false
    fact2502) (dec_false fact2503) (dec_false fact2504) (dec_false fact2505) (dec_false fact2506)
    (dec_false fact2507) (dec_false fact2508) (dec_false fact2509) (dec_false fact2510) (dec_false
    fact2511) (dec_false fact2512) (dec_true fact2513) (dec_true fact2514) (dec_true fact2515)

/-- Existence of the indicated topological profile. -/
theorem existsRow1260 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939549056 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (Prop)), inferInstance, realises1260⟩
-- 000000011011011000000000000111: indiscrete-loop-blowup(sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1270 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Prop)))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Prop)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (Prop))) := ⟨fact2516, fact2517, fact2521, fact2522,
    fact2523, fact2520, fact2524, fact2525, fact2526, fact2527, fact2528, fact2529, fact2530,
    fact2531, fact2532, fact2533, fact2534, fact2535, fact2536, fact2537, fact2538, fact2539,
    fact2540, fact2541, fact2542, fact2543, fact2544, fact2545, fact2546, fact2547⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1270 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (Prop)) = (fun i ↦
    (939552128 : Nat).testBit i.val) :=
  Core.mk_realises 939552128 (dec_false fact2516) (dec_false fact2517) (dec_false fact2521)
    (dec_false fact2522) (dec_false fact2523) (dec_false fact2520) (dec_false fact2524) (dec_true
    fact2525) (dec_true fact2526) (dec_false fact2527) (dec_true fact2528) (dec_true fact2529)
    (dec_false fact2530) (dec_true fact2531) (dec_true fact2532) (dec_false fact2533) (dec_false
    fact2534) (dec_false fact2535) (dec_false fact2536) (dec_false fact2537) (dec_false fact2538)
    (dec_false fact2539) (dec_false fact2540) (dec_false fact2541) (dec_false fact2542) (dec_false
    fact2543) (dec_false fact2544) (dec_true fact2545) (dec_true fact2546) (dec_true fact2547)

/-- Existence of the indicated topological profile. -/
theorem existsRow1270 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939552128 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (Prop)), inferInstance, realises1270⟩
-- 100000011011011000000000000111: wedge(unit-interval, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1271 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (Prop)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (Prop)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (Prop))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (Prop)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (Prop)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (Prop))) := ⟨fact2548, fact2549, fact2550,
    fact2551, fact2552, fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559,
    fact2560, fact2561, fact2562, fact2563, fact2565, fact2566, fact2564, fact2567, fact2568,
    fact2569, fact2570, fact2571, fact2572, fact2573, fact2574, fact2575, fact2576, fact2577⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1271 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval) (Prop)) =
    (fun i ↦ (939552129 : Nat).testBit i.val) :=
  Core.mk_realises 939552129 (dec_true fact2548) (dec_false fact2549) (dec_false fact2550)
    (dec_false fact2551) (dec_false fact2552) (dec_false fact2553) (dec_false fact2554) (dec_true
    fact2555) (dec_true fact2556) (dec_false fact2557) (dec_true fact2558) (dec_true fact2559)
    (dec_false fact2560) (dec_true fact2561) (dec_true fact2562) (dec_false fact2563) (dec_false
    fact2565) (dec_false fact2566) (dec_false fact2564) (dec_false fact2567) (dec_false fact2568)
    (dec_false fact2569) (dec_false fact2570) (dec_false fact2571) (dec_false fact2572) (dec_false
    fact2573) (dec_false fact2574) (dec_true fact2575) (dec_true fact2576) (dec_true fact2577)

/-- Existence of the indicated topological profile. -/
theorem existsRow1271 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939552129 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (Prop)), inferInstance, realises1271⟩
-- 100000011011111000000000000111: sierpinski-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1281 : (T0Space TopologyByExample.SierpinskiCircle) ∧ (¬(T1Space
    TopologyByExample.SierpinskiCircle)) ∧ (¬(T2Space TopologyByExample.SierpinskiCircle)) ∧
    (¬(T25Space TopologyByExample.SierpinskiCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.SierpinskiCircle)) ∧
    (¬(RegularSpace TopologyByExample.SierpinskiCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.SierpinskiCircle)) ∧ (NormalSpace TopologyByExample.SierpinskiCircle) ∧
    (CompletelyNormalSpace TopologyByExample.SierpinskiCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.SierpinskiCircle)) ∧ (PreconnectedSpace TopologyByExample.SierpinskiCircle) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.SierpinskiCircle) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.SierpinskiCircle) ∧
    (LocallyConnectedSpace TopologyByExample.SierpinskiCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.SierpinskiCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.SierpinskiCircle)) ∧ (¬(DiscreteTopology TopologyByExample.SierpinskiCircle))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.SierpinskiCircle)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.SierpinskiCircle)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.SierpinskiCircle) ∧
    (CompactSpace TopologyByExample.SierpinskiCircle) ∧ (ParacompactSpace
    TopologyByExample.SierpinskiCircle) := ⟨Shared03.fact1109, Shared03.fact1110, fact1785,
    fact1787, fact1789, fact1647, fact1649, fact770, fact769, fact2342, Shared03.fact1100,
    Shared03.fact1099, Shared03.fact1097, Shared03.fact1107, Shared03.fact1106, Shared03.fact1105,
    fact2578, fact781, fact780, fact2579, fact2580, fact2581, fact2582, fact2583, fact2584,
    fact2585, fact2586, Shared03.fact1103, Shared03.fact1098, Shared03.fact1108⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1281 : Core.studyRow (TopologyByExample.SierpinskiCircle) = (fun i ↦ (939556225 :
    Nat).testBit i.val) :=
  Core.mk_realises 939556225 (dec_true Shared03.fact1109) (dec_false Shared03.fact1110) (dec_false
    fact1785) (dec_false fact1787) (dec_false fact1789) (dec_false fact1647) (dec_false fact1649)
    (dec_true fact770) (dec_true fact769) (dec_false fact2342) (dec_true Shared03.fact1100)
    (dec_true Shared03.fact1099) (dec_true Shared03.fact1097) (dec_true Shared03.fact1107)
    (dec_true Shared03.fact1106) (dec_false Shared03.fact1105) (dec_false fact2578) (dec_false
    fact781) (dec_false fact780) (dec_false fact2579) (dec_false fact2580) (dec_false fact2581)
    (dec_false fact2582) (dec_false fact2583) (dec_false fact2584) (dec_false fact2585) (dec_false
    fact2586) (dec_true Shared03.fact1103) (dec_true Shared03.fact1098) (dec_true
    Shared03.fact1108)

/-- Existence of the indicated topological profile. -/
theorem existsRow1281 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939556225 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SierpinskiCircle), inferInstance, realises1281⟩
-- 100000000011111000100000000111: wedge(open-extension(sierpinski-circle), cofinite-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1354 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ))) := ⟨fact2589, fact2592, fact2593,
    fact2594, fact2595, fact2596, fact2597, fact2598, fact2599, fact2600, fact2602, fact2604,
    fact2606, fact2608, fact2610, fact2612, fact2615, fact2616, fact2618, fact2619, fact2620,
    fact2621, fact2622, fact2623, fact2613, fact2624, fact2625, fact2628, fact2630, fact2632⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1354 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)) =
    (fun i ↦ (939817985 : Nat).testBit i.val) :=
  Core.mk_realises 939817985 (dec_true fact2589) (dec_false fact2592) (dec_false fact2593)
    (dec_false fact2594) (dec_false fact2595) (dec_false fact2596) (dec_false fact2597) (dec_false
    fact2598) (dec_false fact2599) (dec_false fact2600) (dec_true fact2602) (dec_true fact2604)
    (dec_true fact2606) (dec_true fact2608) (dec_true fact2610) (dec_false fact2612) (dec_false
    fact2615) (dec_false fact2616) (dec_true fact2618) (dec_false fact2619) (dec_false fact2620)
    (dec_false fact2621) (dec_false fact2622) (dec_false fact2623) (dec_false fact2613) (dec_false
    fact2624) (dec_false fact2625) (dec_true fact2628) (dec_true fact2630) (dec_true fact2632)

/-- Existence of the indicated topological profile. -/
theorem existsRow1354 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939817985 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) (CofiniteTopology ℝ)), inferInstance, realises1354⟩
-- 100000011011111000100000000111: open-extension(sierpinski-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1359 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle))) := ⟨fact2588, fact2591, fact2633, fact2634, fact2635,
    fact2636, fact2637, fact2638, fact2639, fact2640, fact2601, fact2603, fact2605, fact2607,
    fact2609, fact2611, fact2641, fact2642, fact2617, fact2643, fact2644, fact2645, fact2646,
    fact2647, fact2648, fact2649, fact2650, fact2627, fact2629, fact2631⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1359 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.SierpinskiCircle)) = (fun i ↦ (939818369 : Nat).testBit i.val) :=
  Core.mk_realises 939818369 (dec_true fact2588) (dec_false fact2591) (dec_false fact2633)
    (dec_false fact2634) (dec_false fact2635) (dec_false fact2636) (dec_false fact2637) (dec_true
    fact2638) (dec_true fact2639) (dec_false fact2640) (dec_true fact2601) (dec_true fact2603)
    (dec_true fact2605) (dec_true fact2607) (dec_true fact2609) (dec_false fact2611) (dec_false
    fact2641) (dec_false fact2642) (dec_true fact2617) (dec_false fact2643) (dec_false fact2644)
    (dec_false fact2645) (dec_false fact2646) (dec_false fact2647) (dec_false fact2648) (dec_false
    fact2649) (dec_false fact2650) (dec_true fact2627) (dec_true fact2629) (dec_true fact2631)

/-- Existence of the indicated topological profile. -/
theorem existsRow1359 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939818369 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.SierpinskiCircle)), inferInstance,
    realises1359⟩
-- 100000010011000011100000000111: open-extension(rudin-dowker-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1372 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space))) := ⟨fact2651, fact2652, fact2653, fact2654, fact2655,
    fact2656, fact2657, fact2658, fact2659, fact2660, fact2661, fact2662, fact2663, fact2664,
    fact2665, fact2666, fact2668, fact2667, fact2669, fact2670, fact2671, fact2672, fact2673,
    fact2674, fact2675, fact2676, fact2677, fact2679, fact2680, fact2681⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1372 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.RudinDowker.Space)) = (fun i ↦ (939986049 : Nat).testBit i.val) :=
  Core.mk_realises 939986049 (dec_true fact2651) (dec_false fact2652) (dec_false fact2653)
    (dec_false fact2654) (dec_false fact2655) (dec_false fact2656) (dec_false fact2657) (dec_true
    fact2658) (dec_false fact2659) (dec_false fact2660) (dec_true fact2661) (dec_true fact2662)
    (dec_false fact2663) (dec_false fact2664) (dec_false fact2665) (dec_false fact2666) (dec_true
    fact2668) (dec_true fact2667) (dec_true fact2669) (dec_false fact2670) (dec_false fact2671)
    (dec_false fact2672) (dec_false fact2673) (dec_false fact2674) (dec_false fact2675) (dec_false
    fact2676) (dec_false fact2677) (dec_true fact2679) (dec_true fact2680) (dec_true fact2681)

/-- Existence of the indicated topological profile. -/
theorem existsRow1372 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939986049 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.RudinDowker.Space)), inferInstance,
    realises1372⟩
-- 111111111110000000010000000111: split-interval-pseudo-arc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1382 : (T0Space TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (T1Space
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (T2Space
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (T25Space
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (RegularSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (CompletelyRegularSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (NormalSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (CompletelyNormalSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (PerfectlyNormalSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (PreconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space))
    ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(DiscreteTopology TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.SplitIntervalPseudoArc.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.SplitIntervalPseudoArc.Space)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (CompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) ∧ (ParacompactSpace
    TopologyByExample.SplitIntervalPseudoArc.Space) := ⟨fact2684, fact2683, fact2694, fact2696,
    fact2695, fact2697, fact2689, fact2687, fact2686, fact2685, fact2698, fact2702, fact2703,
    fact2704, fact2705, fact2706, fact2710, fact2711, fact2709, fact2682, fact2712, fact2713,
    fact2714, fact2715, fact2700, fact2699, fact2716, fact2718, fact2690, fact2719⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1382 : Core.studyRow (TopologyByExample.SplitIntervalPseudoArc.Space) = (fun i ↦
    (940050431 : Nat).testBit i.val) :=
  Core.mk_realises 940050431 (dec_true fact2684) (dec_true fact2683) (dec_true fact2694) (dec_true
    fact2696) (dec_true fact2695) (dec_true fact2697) (dec_true fact2689) (dec_true fact2687)
    (dec_true fact2686) (dec_true fact2685) (dec_true fact2698) (dec_false fact2702) (dec_false
    fact2703) (dec_false fact2704) (dec_false fact2705) (dec_false fact2706) (dec_false fact2710)
    (dec_false fact2711) (dec_false fact2709) (dec_true fact2682) (dec_false fact2712) (dec_false
    fact2713) (dec_false fact2714) (dec_false fact2715) (dec_false fact2700) (dec_false fact2699)
    (dec_false fact2716) (dec_true fact2718) (dec_true fact2690) (dec_true fact2719)

/-- Existence of the indicated topological profile. -/
theorem existsRow1382 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940050431 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.SplitIntervalPseudoArc.Space), inferInstance, realises1382⟩
-- 100000011000011000000001000111: sum(sierpinski-space, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1416 : (T0Space ((Prop) ⊕ (Prop))) ∧ (¬(T1Space ((Prop) ⊕ (Prop)))) ∧ (¬(T2Space
    ((Prop) ⊕ (Prop)))) ∧ (¬(T25Space ((Prop) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Prop) ⊕ (Prop)))) ∧ (¬(RegularSpace ((Prop) ⊕
    (Prop)))) ∧ (¬(CompletelyRegularSpace ((Prop) ⊕ (Prop)))) ∧ (NormalSpace ((Prop) ⊕ (Prop))) ∧
    (CompletelyNormalSpace ((Prop) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace ((Prop) ⊕ (Prop)))) ∧
    (¬(PreconnectedSpace ((Prop) ⊕ (Prop)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((Prop) ⊕
    (Prop)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((Prop) ⊕ (Prop)))) ∧ (LocallyConnectedSpace
    ((Prop) ⊕ (Prop))) ∧ (LocallyPathConnectedSpace ((Prop) ⊕ (Prop))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Prop) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Prop) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Prop) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Prop) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((Prop) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((Prop) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace ((Prop) ⊕ (Prop))))
    ∧ (¬(ZeroDimensionalSpace ((Prop) ⊕ (Prop)))) ∧ (TopologyByExample.ScatteredSpace ((Prop) ⊕
    (Prop))) ∧ (¬(DiscreteTopology ((Prop) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Prop) ⊕ (Prop)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Prop) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Prop) ⊕ (Prop))) ∧ (CompactSpace ((Prop) ⊕
    (Prop))) ∧ (ParacompactSpace ((Prop) ⊕ (Prop))) := ⟨fact2720, fact2721, fact2722, fact2723,
    fact2724, fact2725, fact2726, fact2727, fact2728, fact2729, fact2730, fact2731, fact2732,
    fact2733, fact2734, fact2735, fact2736, fact2737, fact2738, fact2739, fact2740, fact2741,
    fact2742, fact2743, fact2744, fact2745, fact2746, fact2747, fact2748, fact2749⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1416 : Core.studyRow ((Prop) ⊕ (Prop)) = (fun i ↦ (947937665 : Nat).testBit i.val)
    :=
  Core.mk_realises 947937665 (dec_true fact2720) (dec_false fact2721) (dec_false fact2722)
    (dec_false fact2723) (dec_false fact2724) (dec_false fact2725) (dec_false fact2726) (dec_true
    fact2727) (dec_true fact2728) (dec_false fact2729) (dec_false fact2730) (dec_false fact2731)
    (dec_false fact2732) (dec_true fact2733) (dec_true fact2734) (dec_false fact2735) (dec_false
    fact2736) (dec_false fact2737) (dec_false fact2738) (dec_false fact2739) (dec_false fact2740)
    (dec_false fact2741) (dec_false fact2742) (dec_true fact2743) (dec_false fact2744) (dec_false
    fact2745) (dec_false fact2746) (dec_true fact2747) (dec_true fact2748) (dec_true fact2749)

/-- Existence of the indicated topological profile. -/
theorem existsRow1416 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947937665 : Nat).testBit i.val) :=
  ⟨((Prop) ⊕ (Prop)), inferInstance, realises1416⟩
-- 100000011011011011100001000111: sierpinski-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1432 : (T0Space Prop) ∧ (¬(T1Space Prop)) ∧ (¬(T2Space Prop)) ∧ (¬(T25Space Prop))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace Prop)) ∧ (¬(RegularSpace Prop)) ∧
    (¬(CompletelyRegularSpace Prop)) ∧ (NormalSpace Prop) ∧ (CompletelyNormalSpace Prop) ∧
    (¬(PerfectlyNormalSpace Prop)) ∧ (PreconnectedSpace Prop) ∧
    (TopologyByExample.PathPreconnectedSpace Prop) ∧ (¬(TopologyByExample.ArcConnectedSpace Prop))
    ∧ (LocallyConnectedSpace Prop) ∧ (LocallyPathConnectedSpace Prop) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace Prop)) ∧ (TopologyByExample.BiconnectedSpace
    Prop) ∧ (TopologyByExample.HasDispersionPoint Prop) ∧ (TopologyByExample.StronglyConnectedSpace
    Prop) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace Prop)) ∧ (¬(TotallyDisconnectedSpace
    Prop)) ∧ (¬(TotallySeparatedSpace Prop)) ∧ (¬(ZeroDimensionalSpace Prop)) ∧
    (TopologyByExample.ScatteredSpace Prop) ∧ (¬(DiscreteTopology Prop)) ∧
    (¬(TopologicalSpace.MetrizableSpace Prop)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    Prop)) ∧ (TopologyByExample.CountablyMetacompactSpace Prop) ∧ (CompactSpace Prop) ∧
    (ParacompactSpace Prop) := ⟨Shared01.fact1003, Shared01.fact1004, Shared01.fact1005,
    Shared01.fact1027, Shared01.fact1028, Shared01.fact1017, Shared01.fact1018, Shared01.fact1021,
    Shared01.fact1015, Shared01.fact1033, Shared01.fact1020, Shared01.fact1019, Shared01.fact1011,
    Shared01.fact1024, Shared01.fact1023, Shared01.fact1031, fact2750, Shared01.fact1022,
    Shared01.fact1034, Shared01.fact1036, Shared01.fact1035, Shared01.fact1037, Shared01.fact1039,
    Shared01.fact1008, Shared01.fact1026, Shared01.fact1013, Shared01.fact1014, Shared01.fact1025,
    Shared01.fact1012, Shared01.fact1032⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1432 : Core.studyRow (Prop) = (fun i ↦ (948399489 : Nat).testBit i.val) :=
  Core.mk_realises 948399489 (dec_true Shared01.fact1003) (dec_false Shared01.fact1004) (dec_false
    Shared01.fact1005) (dec_false Shared01.fact1027) (dec_false Shared01.fact1028) (dec_false
    Shared01.fact1017) (dec_false Shared01.fact1018) (dec_true Shared01.fact1021) (dec_true
    Shared01.fact1015) (dec_false Shared01.fact1033) (dec_true Shared01.fact1020) (dec_true
    Shared01.fact1019) (dec_false Shared01.fact1011) (dec_true Shared01.fact1024) (dec_true
    Shared01.fact1023) (dec_false Shared01.fact1031) (dec_true fact2750) (dec_true
    Shared01.fact1022) (dec_true Shared01.fact1034) (dec_false Shared01.fact1036) (dec_false
    Shared01.fact1035) (dec_false Shared01.fact1037) (dec_false Shared01.fact1039) (dec_true
    Shared01.fact1008) (dec_false Shared01.fact1026) (dec_false Shared01.fact1013) (dec_false
    Shared01.fact1014) (dec_true Shared01.fact1025) (dec_true Shared01.fact1012) (dec_true
    Shared01.fact1032)

/-- Existence of the indicated topological profile. -/
theorem existsRow1432 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948399489 : Nat).testBit i.val) :=
  ⟨(Prop), inferInstance, realises1432⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard14
