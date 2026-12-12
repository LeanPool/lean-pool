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
public import LeanPool.TopologyByExample.Spaces.AppertSpace
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.HausdorffNormalCompactParacompactSpaces
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LexicographicHilbertCube
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrder
public import LeanPool.TopologyByExample.Spaces.LongLexicographicProduct
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart01
import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.MixedRay
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.ScatteredDoubleSolomon
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
public import LeanPool.TopologyByExample.Spaces.SineCurves
public import LeanPool.TopologyByExample.Spaces.SolomonCovering
public import LeanPool.TopologyByExample.Spaces.SolomonFamilies
public import LeanPool.TopologyByExample.Spaces.SolomonScattered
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
import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard09.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness517 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) := ⟨fact1498, fact1499, fact1500, fact1501, fact1502,
    fact1503, fact1504, fact1505, fact1506, fact1507, fact1509, fact1510, fact1511, fact1513,
    fact1514, fact1515, fact1516, fact1517, fact1518, fact1519, fact1520, fact1521, fact1522,
    fact1523, fact1524, fact1525, fact1526, fact1527, fact1528, fact1529⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises517 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) = (fun i ↦ (134226400 :
    Nat).testBit i.val) :=
  Core.mk_realises 134226400 (dec_false fact1498) (dec_false fact1499) (dec_false fact1500)
    (dec_false fact1501) (dec_false fact1502) (dec_true fact1503) (dec_true fact1504) (dec_true
    fact1505) (dec_true fact1506) (dec_false fact1507) (dec_false fact1509) (dec_false fact1510)
    (dec_false fact1511) (dec_true fact1513) (dec_false fact1514) (dec_false fact1515) (dec_false
    fact1516) (dec_false fact1517) (dec_false fact1518) (dec_false fact1519) (dec_false fact1520)
    (dec_false fact1521) (dec_false fact1522) (dec_false fact1523) (dec_false fact1524) (dec_false
    fact1525) (dec_false fact1526) (dec_true fact1527) (dec_false fact1528) (dec_false fact1529)

/-- Existence of the indicated topological profile. -/
theorem existsRow517 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226400 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))), inferInstance, realises517⟩
-- 111111111000010000000000000100: sum(long-circle, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness518 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine))) ∧ (T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine))) ∧ (T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧
    (CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(PreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine))) ∧ (¬(CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)))) := ⟨fact1530,
    fact1531, fact1532, fact1533, fact1534, fact1535, fact1536, fact1537, fact1538, fact1539,
    fact1541, fact1542, fact1543, fact1544, fact1545, fact1546, fact1547, fact1549, fact1550,
    fact1548, fact1551, fact1552, fact1553, fact1554, fact1555, fact1556, fact1557, fact1558,
    fact1559, fact1560⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises518 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.LongLine)) = (fun i ↦ (134226431 : Nat).testBit i.val) :=
  Core.mk_realises 134226431 (dec_true fact1530) (dec_true fact1531) (dec_true fact1532) (dec_true
    fact1533) (dec_true fact1534) (dec_true fact1535) (dec_true fact1536) (dec_true fact1537)
    (dec_true fact1538) (dec_false fact1539) (dec_false fact1541) (dec_false fact1542) (dec_false
    fact1543) (dec_true fact1544) (dec_false fact1545) (dec_false fact1546) (dec_false fact1547)
    (dec_false fact1549) (dec_false fact1550) (dec_false fact1548) (dec_false fact1551) (dec_false
    fact1552) (dec_false fact1553) (dec_false fact1554) (dec_false fact1555) (dec_false fact1556)
    (dec_false fact1557) (dec_true fact1558) (dec_false fact1559) (dec_false fact1560)

/-- Existence of the indicated topological profile. -/
theorem existsRow518 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134226431 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.LongLine)), inferInstance,
    realises518⟩
-- 000001100010010000000000000100: indiscrete-loop-blowup(long-lexicographic-product)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness530 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)))) :=
    ⟨fact1565, fact1566, fact1567, fact1568, fact1569, fact1572, fact1573, fact1575, fact1577,
    fact1581, fact1583, fact1587, fact1589, fact1591, fact1593, fact1594, fact1595, fact1596,
    fact1597, fact1598, fact1599, fact1600, fact1601, fact1602, fact1603, fact1604, fact1605,
    fact1610, fact1613, fact1614⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises530 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicProduct)) = (fun i ↦ (134227040 : Nat).testBit i.val) :=
  Core.mk_realises 134227040 (dec_false fact1565) (dec_false fact1566) (dec_false fact1567)
    (dec_false fact1568) (dec_false fact1569) (dec_true fact1572) (dec_true fact1573) (dec_false
    fact1575) (dec_false fact1577) (dec_false fact1581) (dec_true fact1583) (dec_false fact1587)
    (dec_false fact1589) (dec_true fact1591) (dec_false fact1593) (dec_false fact1594) (dec_false
    fact1595) (dec_false fact1596) (dec_false fact1597) (dec_false fact1598) (dec_false fact1599)
    (dec_false fact1600) (dec_false fact1601) (dec_false fact1602) (dec_false fact1603) (dec_false
    fact1604) (dec_false fact1605) (dec_true fact1610) (dec_false fact1613) (dec_false fact1614)

/-- Existence of the indicated topological profile. -/
theorem existsRow530 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227040 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicProduct)),
    inferInstance, realises530⟩
-- 000001111010010000000000000100: indiscrete-loop-blowup(long-lexicographic-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness538 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay))))
    ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay))) ∧
    (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))
    ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)))) :=
    ⟨fact1619, fact1620, fact1621, fact1622, fact1623, fact1628, fact1630, fact1633, fact1634,
    fact1636, fact1638, fact1643, fact1645, fact1647, fact1651, fact1652, fact1653, fact1654,
    fact1655, fact1656, fact1657, fact1658, fact1659, fact1660, fact1661, fact1662, fact1663,
    fact1668, fact1669, fact1671⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises538 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLexicographicRay)) = (fun i ↦ (134227424 : Nat).testBit i.val) :=
  Core.mk_realises 134227424 (dec_false fact1619) (dec_false fact1620) (dec_false fact1621)
    (dec_false fact1622) (dec_false fact1623) (dec_true fact1628) (dec_true fact1630) (dec_true
    fact1633) (dec_true fact1634) (dec_false fact1636) (dec_true fact1638) (dec_false fact1643)
    (dec_false fact1645) (dec_true fact1647) (dec_false fact1651) (dec_false fact1652) (dec_false
    fact1653) (dec_false fact1654) (dec_false fact1655) (dec_false fact1656) (dec_false fact1657)
    (dec_false fact1658) (dec_false fact1659) (dec_false fact1660) (dec_false fact1661) (dec_false
    fact1662) (dec_false fact1663) (dec_true fact1668) (dec_false fact1669) (dec_false fact1671)

/-- Existence of the indicated topological profile. -/
theorem existsRow538 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134227424 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLexicographicRay)),
    inferInstance, realises538⟩
-- 000001100011010000000000000100: indiscrete-tail-blowup(uniform-cone(long-lexicographic-product))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness546 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) := ⟨fact1673, fact1674, fact1678, fact1679,
    fact1680, fact1682, fact1684, fact1686, fact1688, fact1690, fact1692, fact1676, fact1677,
    fact1694, fact1696, fact1697, fact1698, fact1699, fact1700, fact1701, fact1702, fact1703,
    fact1704, fact1705, fact1708, fact1709, fact1710, fact1712, fact1714, fact1716⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises546 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) = (fun i ↦
    (134229088 : Nat).testBit i.val) :=
  Core.mk_realises 134229088 (dec_false fact1673) (dec_false fact1674) (dec_false fact1678)
    (dec_false fact1679) (dec_false fact1680) (dec_true fact1682) (dec_true fact1684) (dec_false
    fact1686) (dec_false fact1688) (dec_false fact1690) (dec_true fact1692) (dec_true fact1676)
    (dec_false fact1677) (dec_true fact1694) (dec_false fact1696) (dec_false fact1697) (dec_false
    fact1698) (dec_false fact1699) (dec_false fact1700) (dec_false fact1701) (dec_false fact1702)
    (dec_false fact1703) (dec_false fact1704) (dec_false fact1705) (dec_false fact1708) (dec_false
    fact1709) (dec_false fact1710) (dec_true fact1712) (dec_false fact1714) (dec_false fact1716)

/-- Existence of the indicated topological profile. -/
theorem existsRow546 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229088 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))), inferInstance, realises546⟩
-- 000001111011010000000000000100: indiscrete-tail-blowup(wedge(long-circle, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness552 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) := ⟨Shared03.fact475,
    Shared03.fact478, Shared03.fact458, Shared03.fact459, Shared03.fact460, fact1718, fact1720,
    Shared03.fact471, Shared03.fact432, Shared03.fact466, Shared03.fact441, Shared03.fact457,
    Shared03.fact401, Shared03.fact422, Shared03.fact425, Shared03.fact462, Shared03.fact402,
    Shared03.fact461, Shared03.fact477, Shared03.fact479, Shared03.fact480, Shared03.fact481,
    Shared03.fact452, Shared03.fact476, Shared03.fact453, Shared03.fact467, Shared03.fact426,
    Shared03.fact451, Shared03.fact416, Shared03.fact474⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises552 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) = (fun i ↦ (134229472 : Nat).testBit i.val) :=
  Core.mk_realises 134229472 (dec_false Shared03.fact475) (dec_false Shared03.fact478) (dec_false
    Shared03.fact458) (dec_false Shared03.fact459) (dec_false Shared03.fact460) (dec_true fact1718)
    (dec_true fact1720) (dec_true Shared03.fact471) (dec_true Shared03.fact432) (dec_false
    Shared03.fact466) (dec_true Shared03.fact441) (dec_true Shared03.fact457) (dec_false
    Shared03.fact401) (dec_true Shared03.fact422) (dec_false Shared03.fact425) (dec_false
    Shared03.fact462) (dec_false Shared03.fact402) (dec_false Shared03.fact461) (dec_false
    Shared03.fact477) (dec_false Shared03.fact479) (dec_false Shared03.fact480) (dec_false
    Shared03.fact481) (dec_false Shared03.fact452) (dec_false Shared03.fact476) (dec_false
    Shared03.fact453) (dec_false Shared03.fact467) (dec_false Shared03.fact426) (dec_true
    Shared03.fact451) (dec_false Shared03.fact416) (dec_false Shared03.fact474)

/-- Existence of the indicated topological profile. -/
theorem existsRow552 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134229472 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))), inferInstance, realises552⟩
-- 000001100011110000000000000100: indiscrete-loop-blowup(uniform-cone(long-lexicographic-product))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness563 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))))) := ⟨fact1721, fact1722, fact1723, fact1724,
    fact1725, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731, fact1732, fact1734,
    fact1735, fact1736, fact1737, fact1738, fact1739, fact1740, fact1741, fact1742, fact1743,
    fact1744, fact1745, fact1747, fact1748, fact1749, fact1750, fact1751, fact1752⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises563 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) = (fun i ↦
    (134233184 : Nat).testBit i.val) :=
  Core.mk_realises 134233184 (dec_false fact1721) (dec_false fact1722) (dec_false fact1723)
    (dec_false fact1724) (dec_false fact1725) (dec_true fact1726) (dec_true fact1727) (dec_false
    fact1728) (dec_false fact1729) (dec_false fact1730) (dec_true fact1731) (dec_true fact1732)
    (dec_true fact1734) (dec_true fact1735) (dec_false fact1736) (dec_false fact1737) (dec_false
    fact1738) (dec_false fact1739) (dec_false fact1740) (dec_false fact1741) (dec_false fact1742)
    (dec_false fact1743) (dec_false fact1744) (dec_false fact1745) (dec_false fact1747) (dec_false
    fact1748) (dec_false fact1749) (dec_true fact1750) (dec_false fact1751) (dec_false fact1752)

/-- Existence of the indicated topological profile. -/
theorem existsRow563 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233184 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))), inferInstance, realises563⟩
-- 111111100011110000000000000100: uniform-cone(long-lexicographic-product)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness564 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (T2Space (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (T25Space (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) ∧ (RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) ∧
    (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)))) := ⟨fact1754, fact1755, fact1758, fact1759,
    fact1761, fact1681, fact1683, fact1685, fact1687, fact1689, fact1691, fact1675, fact1733,
    fact1693, fact1695, fact1762, fact1763, fact1764, fact1765, fact1767, fact1771, fact1772,
    fact1773, fact1774, fact1770, fact1769, fact1776, fact1711, fact1713, fact1715⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises564 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.LongLexicographicProduct)) = (fun i ↦ (134233215 : Nat).testBit i.val) :=
  Core.mk_realises 134233215 (dec_true fact1754) (dec_true fact1755) (dec_true fact1758) (dec_true
    fact1759) (dec_true fact1761) (dec_true fact1681) (dec_true fact1683) (dec_false fact1685)
    (dec_false fact1687) (dec_false fact1689) (dec_true fact1691) (dec_true fact1675) (dec_true
    fact1733) (dec_true fact1693) (dec_false fact1695) (dec_false fact1762) (dec_false fact1763)
    (dec_false fact1764) (dec_false fact1765) (dec_false fact1767) (dec_false fact1771) (dec_false
    fact1772) (dec_false fact1773) (dec_false fact1774) (dec_false fact1770) (dec_false fact1769)
    (dec_false fact1776) (dec_true fact1711) (dec_false fact1713) (dec_false fact1715)

/-- Existence of the indicated topological profile. -/
theorem existsRow564 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233215 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.LongLexicographicProduct)), inferInstance,
    realises564⟩
-- 100000011011110000000000000100: wedge(long-line, open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness570 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) := ⟨fact1777,
    fact1778, fact1779, fact1780, fact1781, fact1782, fact1783, fact1784, fact1785, fact1786,
    fact1787, fact1788, fact1789, fact1790, fact1791, fact1792, fact1793, fact1794, fact1795,
    fact1796, fact1797, fact1798, fact1799, fact1800, fact1801, fact1802, fact1803, fact1804,
    fact1805, fact1806⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises570 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (134233473 : Nat).testBit i.val) :=
  Core.mk_realises 134233473 (dec_true fact1777) (dec_false fact1778) (dec_false fact1779)
    (dec_false fact1780) (dec_false fact1781) (dec_false fact1782) (dec_false fact1783) (dec_true
    fact1784) (dec_true fact1785) (dec_false fact1786) (dec_true fact1787) (dec_true fact1788)
    (dec_true fact1789) (dec_true fact1790) (dec_false fact1791) (dec_false fact1792) (dec_false
    fact1793) (dec_false fact1794) (dec_false fact1795) (dec_false fact1796) (dec_false fact1797)
    (dec_false fact1798) (dec_false fact1799) (dec_false fact1800) (dec_false fact1801) (dec_false
    fact1802) (dec_false fact1803) (dec_true fact1804) (dec_false fact1805) (dec_false fact1806)

/-- Existence of the indicated topological profile. -/
theorem existsRow570 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233473 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises570⟩
-- 000001111011110000000000000100: indiscrete-loop-blowup(wedge(long-circle, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness571 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))))) := ⟨Shared02.fact455,
    Shared02.fact456, Shared02.fact457, Shared02.fact458, Shared02.fact459, fact1807, fact1808,
    Shared02.fact470, Shared02.fact434, Shared02.fact465, Shared02.fact442, Shared02.fact476,
    Shared02.fact414, Shared02.fact424, Shared02.fact427, Shared02.fact461, Shared02.fact415,
    Shared02.fact460, Shared02.fact478, Shared02.fact479, Shared02.fact480, Shared02.fact481,
    Shared02.fact453, Shared02.fact477, Shared02.fact454, Shared02.fact466, Shared02.fact428,
    Shared02.fact452, Shared02.fact418, Shared02.fact473⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises571 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) = (fun i ↦ (134233568 : Nat).testBit i.val) :=
  Core.mk_realises 134233568 (dec_false Shared02.fact455) (dec_false Shared02.fact456) (dec_false
    Shared02.fact457) (dec_false Shared02.fact458) (dec_false Shared02.fact459) (dec_true fact1807)
    (dec_true fact1808) (dec_true Shared02.fact470) (dec_true Shared02.fact434) (dec_false
    Shared02.fact465) (dec_true Shared02.fact442) (dec_true Shared02.fact476) (dec_true
    Shared02.fact414) (dec_true Shared02.fact424) (dec_false Shared02.fact427) (dec_false
    Shared02.fact461) (dec_false Shared02.fact415) (dec_false Shared02.fact460) (dec_false
    Shared02.fact478) (dec_false Shared02.fact479) (dec_false Shared02.fact480) (dec_false
    Shared02.fact481) (dec_false Shared02.fact453) (dec_false Shared02.fact477) (dec_false
    Shared02.fact454) (dec_false Shared02.fact466) (dec_false Shared02.fact428) (dec_true
    Shared02.fact452) (dec_false Shared02.fact418) (dec_false Shared02.fact473)

/-- Existence of the indicated topological profile. -/
theorem existsRow571 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233568 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))), inferInstance, realises571⟩
-- 111111111011110000000000000100: wedge(long-circle, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness572 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.LongLine))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)))) := ⟨fact1809, fact1810, fact1811, fact1812, fact1813, fact1717,
    fact1719, Shared03.fact470, Shared03.fact431, Shared03.fact465, Shared03.fact440,
    Shared03.fact456, Shared03.fact1221, Shared03.fact421, Shared03.fact424, fact1814, fact1815,
    fact1816, fact1817, fact1818, fact1819, fact1820, fact1821, fact1822, fact1823, fact1824,
    fact1825, Shared03.fact450, Shared03.fact415, Shared03.fact473⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises572 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.LongLine)) = (fun i ↦ (134233599 :
    Nat).testBit i.val) :=
  Core.mk_realises 134233599 (dec_true fact1809) (dec_true fact1810) (dec_true fact1811) (dec_true
    fact1812) (dec_true fact1813) (dec_true fact1717) (dec_true fact1719) (dec_true
    Shared03.fact470) (dec_true Shared03.fact431) (dec_false Shared03.fact465) (dec_true
    Shared03.fact440) (dec_true Shared03.fact456) (dec_true Shared03.fact1221) (dec_true
    Shared03.fact421) (dec_false Shared03.fact424) (dec_false fact1814) (dec_false fact1815)
    (dec_false fact1816) (dec_false fact1817) (dec_false fact1818) (dec_false fact1819) (dec_false
    fact1820) (dec_false fact1821) (dec_false fact1822) (dec_false fact1823) (dec_false fact1824)
    (dec_false fact1825) (dec_true Shared03.fact450) (dec_false Shared03.fact415) (dec_false
    Shared03.fact473)

/-- Existence of the indicated topological profile. -/
theorem existsRow572 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134233599 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.LongLine)), inferInstance, realises572⟩
-- 000001111000011000000000000100: sum(long-line, indiscrete-loop-blowup(long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness585 : (¬(T0Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(T1Space
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(T2Space ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (RegularSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (CompletelyRegularSpace ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (NormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (CompletelyNormalSpace ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))) := ⟨fact1826,
    fact1827, fact1828, fact1829, fact1830, fact1831, fact1832, fact1833, fact1834, fact1835,
    fact1836, fact1837, fact1838, fact1839, fact1840, fact1841, fact1842, fact1843, fact1844,
    fact1845, fact1846, fact1847, fact1848, fact1849, fact1850, fact1851, fact1852, fact1853,
    fact1854, fact1855⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises585 : Core.studyRow ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) = (fun i ↦ (134242784 :
    Nat).testBit i.val) :=
  Core.mk_realises 134242784 (dec_false fact1826) (dec_false fact1827) (dec_false fact1828)
    (dec_false fact1829) (dec_false fact1830) (dec_true fact1831) (dec_true fact1832) (dec_true
    fact1833) (dec_true fact1834) (dec_false fact1835) (dec_false fact1836) (dec_false fact1837)
    (dec_false fact1838) (dec_true fact1839) (dec_true fact1840) (dec_false fact1841) (dec_false
    fact1842) (dec_false fact1843) (dec_false fact1844) (dec_false fact1845) (dec_false fact1846)
    (dec_false fact1847) (dec_false fact1848) (dec_false fact1849) (dec_false fact1850) (dec_false
    fact1851) (dec_false fact1852) (dec_true fact1853) (dec_false fact1854) (dec_false fact1855)

/-- Existence of the indicated topological profile. -/
theorem existsRow585 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134242784 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))), inferInstance, realises585⟩
-- 100000000011011000000000000100: wedge(long-line, closed-extension(long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness588 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))
    ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))
    ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))) := ⟨fact1856, fact1857,
    fact1858, fact1859, fact1860, fact1861, fact1862, fact1863, fact1864, fact1865, fact1866,
    fact1867, fact1868, fact1871, fact1872, fact1873, fact1875, fact1876, fact1877, fact1878,
    fact1879, fact1880, fact1881, fact1882, fact1883, fact1884, fact1885, fact1886, fact1887,
    fact1888⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises588 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))
    = (fun i ↦ (134245377 : Nat).testBit i.val) :=
  Core.mk_realises 134245377 (dec_true fact1856) (dec_false fact1857) (dec_false fact1858)
    (dec_false fact1859) (dec_false fact1860) (dec_false fact1861) (dec_false fact1862) (dec_false
    fact1863) (dec_false fact1864) (dec_false fact1865) (dec_true fact1866) (dec_true fact1867)
    (dec_false fact1868) (dec_true fact1871) (dec_true fact1872) (dec_false fact1873) (dec_false
    fact1875) (dec_false fact1876) (dec_false fact1877) (dec_false fact1878) (dec_false fact1879)
    (dec_false fact1880) (dec_false fact1881) (dec_false fact1882) (dec_false fact1883) (dec_false
    fact1884) (dec_false fact1885) (dec_true fact1886) (dec_false fact1887) (dec_false fact1888)

/-- Existence of the indicated topological profile. -/
theorem existsRow588 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245377 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))), inferInstance, realises588⟩
-- 000000011011011000000000000100: wedge(long-line, open-extension(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness595 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) := ⟨fact1889, fact1890, fact1891,
    fact1892, fact1893, fact1894, fact1895, fact1896, fact1897, fact1898, fact1899, fact1900,
    fact1901, fact1902, fact1903, fact1904, fact1906, fact1907, fact1908, fact1909, fact1910,
    fact1911, fact1912, fact1913, fact1914, fact1915, fact1916, fact1917, fact1918, fact1919⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises595 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLine) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) = (fun i
    ↦ (134245760 : Nat).testBit i.val) :=
  Core.mk_realises 134245760 (dec_false fact1889) (dec_false fact1890) (dec_false fact1891)
    (dec_false fact1892) (dec_false fact1893) (dec_false fact1894) (dec_false fact1895) (dec_true
    fact1896) (dec_true fact1897) (dec_false fact1898) (dec_true fact1899) (dec_true fact1900)
    (dec_false fact1901) (dec_true fact1902) (dec_true fact1903) (dec_false fact1904) (dec_false
    fact1906) (dec_false fact1907) (dec_false fact1908) (dec_false fact1909) (dec_false fact1910)
    (dec_false fact1911) (dec_false fact1912) (dec_false fact1913) (dec_false fact1914) (dec_false
    fact1915) (dec_false fact1916) (dec_true fact1917) (dec_false fact1918) (dec_false fact1919)

/-- Existence of the indicated topological profile. -/
theorem existsRow595 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245760 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLine)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))), inferInstance, realises595⟩
-- 000001111011011000000000000100: indiscrete-tail-blowup(long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness597 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))
    ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)))) := ⟨fact1920, fact1921,
    fact1924, fact1925, fact1926, fact1927, fact1928, fact1929, fact1930, fact1931, fact1932,
    fact1922, fact1923, fact1933, fact1934, fact1935, fact1936, fact1937, fact1938, fact1939,
    fact1940, fact1941, fact1942, fact1943, fact1944, fact1945, fact1946, fact1947, fact1948,
    fact1949⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises597 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.LongLine)) = (fun i ↦ (134245856 : Nat).testBit i.val) :=
  Core.mk_realises 134245856 (dec_false fact1920) (dec_false fact1921) (dec_false fact1924)
    (dec_false fact1925) (dec_false fact1926) (dec_true fact1927) (dec_true fact1928) (dec_true
    fact1929) (dec_true fact1930) (dec_false fact1931) (dec_true fact1932) (dec_true fact1922)
    (dec_false fact1923) (dec_true fact1933) (dec_true fact1934) (dec_false fact1935) (dec_false
    fact1936) (dec_false fact1937) (dec_false fact1938) (dec_false fact1939) (dec_false fact1940)
    (dec_false fact1941) (dec_false fact1942) (dec_false fact1943) (dec_false fact1944) (dec_false
    fact1945) (dec_false fact1946) (dec_true fact1947) (dec_false fact1948) (dec_false fact1949)

/-- Existence of the indicated topological profile. -/
theorem existsRow597 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134245856 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.LongLine)), inferInstance,
    realises597⟩
-- 000001111011111000000000000100: indiscrete-loop-blowup(long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness609 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))
    ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))
    ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)))) := ⟨Shared00.fact382,
    Shared00.fact385, Shared00.fact374, Shared00.fact375, Shared00.fact376, Shared00.fact381,
    Shared00.fact362, Shared00.fact378, Shared00.fact358, Shared00.fact354, Shared00.fact365,
    fact1950, fact1951, fact1512, Shared00.fact372, Shared00.fact373, fact1952, fact1953,
    Shared00.fact384, Shared00.fact386, Shared00.fact387, Shared00.fact388, Shared00.fact369,
    Shared00.fact383, Shared00.fact370, Shared00.fact355, Shared00.fact356, Shared00.fact368,
    Shared00.fact353, Shared00.fact380⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises609 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.LongLine)) = (fun i ↦ (134249952 : Nat).testBit i.val) :=
  Core.mk_realises 134249952 (dec_false Shared00.fact382) (dec_false Shared00.fact385) (dec_false
    Shared00.fact374) (dec_false Shared00.fact375) (dec_false Shared00.fact376) (dec_true
    Shared00.fact381) (dec_true Shared00.fact362) (dec_true Shared00.fact378) (dec_true
    Shared00.fact358) (dec_false Shared00.fact354) (dec_true Shared00.fact365) (dec_true fact1950)
    (dec_true fact1951) (dec_true fact1512) (dec_true Shared00.fact372) (dec_false
    Shared00.fact373) (dec_false fact1952) (dec_false fact1953) (dec_false Shared00.fact384)
    (dec_false Shared00.fact386) (dec_false Shared00.fact387) (dec_false Shared00.fact388)
    (dec_false Shared00.fact369) (dec_false Shared00.fact383) (dec_false Shared00.fact370)
    (dec_false Shared00.fact355) (dec_false Shared00.fact356) (dec_true Shared00.fact368)
    (dec_false Shared00.fact353) (dec_false Shared00.fact380)

/-- Existence of the indicated topological profile. -/
theorem existsRow609 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134249952 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.LongLine)), inferInstance,
    realises609⟩
-- 111111111000011100000000000100: sum(long-line, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness629 : (T0Space ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧
    (T1Space ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧ (T2Space
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧ (T25Space
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (RegularSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (NormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LongLine) ⊕
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)))) := ⟨fact1954, fact1955,
    fact1956, fact1957, fact1958, fact1959, fact1960, fact1961, fact1962, fact1963, fact1964,
    fact1965, fact1966, fact1967, fact1968, fact1969, fact1970, fact1972, fact1973, fact1971,
    fact1974, fact1975, fact1976, fact1977, fact1978, fact1979, fact1980, fact1981, fact1982,
    fact1983⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises629 : Core.studyRow ((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine))
    = (fun i ↦ (134275583 : Nat).testBit i.val) :=
  Core.mk_realises 134275583 (dec_true fact1954) (dec_true fact1955) (dec_true fact1956) (dec_true
    fact1957) (dec_true fact1958) (dec_true fact1959) (dec_true fact1960) (dec_true fact1961)
    (dec_true fact1962) (dec_false fact1963) (dec_false fact1964) (dec_false fact1965) (dec_false
    fact1966) (dec_true fact1967) (dec_true fact1968) (dec_true fact1969) (dec_false fact1970)
    (dec_false fact1972) (dec_false fact1973) (dec_false fact1971) (dec_false fact1974) (dec_false
    fact1975) (dec_false fact1976) (dec_false fact1977) (dec_false fact1978) (dec_false fact1979)
    (dec_false fact1980) (dec_true fact1981) (dec_false fact1982) (dec_false fact1983)

/-- Existence of the indicated topological profile. -/
theorem existsRow629 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134275583 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLine) ⊕ (TopologyByExample.LongLine)), inferInstance, realises629⟩
-- 000001111011111100000000000100: product(indiscrete-pair, long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness652 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(T2Space ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (RegularSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.LongLine))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.LongLine))) ∧ (TopologyByExample.ArcConnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.LongLine))) ∧ (LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.LocallyArcConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.LongLine)))) := ⟨Shared02.fact956, Shared02.fact958, Shared02.fact959,
    Shared02.fact967, Shared02.fact933, Shared02.fact951, Shared02.fact923, Shared02.fact947,
    fact1984, Shared02.fact950, Shared02.fact925, Shared02.fact949, Shared02.fact909,
    Shared02.fact938, Shared02.fact939, Shared02.fact935, fact1985, fact1986, Shared02.fact955,
    Shared02.fact963, Shared02.fact961, Shared02.fact965, Shared02.fact969, Shared02.fact952,
    Shared02.fact929, Shared02.fact944, Shared02.fact917, Shared02.fact927, Shared02.fact911,
    Shared02.fact948⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises652 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.LongLine)) = (fun
    i ↦ (134282720 : Nat).testBit i.val) :=
  Core.mk_realises 134282720 (dec_false Shared02.fact956) (dec_false Shared02.fact958) (dec_false
    Shared02.fact959) (dec_false Shared02.fact967) (dec_false Shared02.fact933) (dec_true
    Shared02.fact951) (dec_true Shared02.fact923) (dec_true Shared02.fact947) (dec_true fact1984)
    (dec_false Shared02.fact950) (dec_true Shared02.fact925) (dec_true Shared02.fact949) (dec_true
    Shared02.fact909) (dec_true Shared02.fact938) (dec_true Shared02.fact939) (dec_true
    Shared02.fact935) (dec_false fact1985) (dec_false fact1986) (dec_false Shared02.fact955)
    (dec_false Shared02.fact963) (dec_false Shared02.fact961) (dec_false Shared02.fact965)
    (dec_false Shared02.fact969) (dec_false Shared02.fact952) (dec_false Shared02.fact929)
    (dec_false Shared02.fact944) (dec_false Shared02.fact917) (dec_true Shared02.fact927)
    (dec_false Shared02.fact911) (dec_false Shared02.fact948)

/-- Existence of the indicated topological profile. -/
theorem existsRow652 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282720 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.LongLine)), inferInstance, realises652⟩
-- 111111111011111100000000000100: long-line

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness653 : (T0Space TopologyByExample.LongLine) ∧ (T1Space TopologyByExample.LongLine) ∧
    (T2Space TopologyByExample.LongLine) ∧ (T25Space TopologyByExample.LongLine) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.LongLine) ∧ (RegularSpace
    TopologyByExample.LongLine) ∧ (CompletelyRegularSpace TopologyByExample.LongLine) ∧
    (NormalSpace TopologyByExample.LongLine) ∧ (CompletelyNormalSpace TopologyByExample.LongLine) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.LongLine)) ∧ (PreconnectedSpace
    TopologyByExample.LongLine) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LongLine) ∧ (TopologyByExample.ArcConnectedSpace TopologyByExample.LongLine)
    ∧ (LocallyConnectedSpace TopologyByExample.LongLine) ∧ (LocallyPathConnectedSpace
    TopologyByExample.LongLine) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LongLine) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LongLine)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LongLine)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LongLine)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LongLine)) ∧ (¬(TotallyDisconnectedSpace TopologyByExample.LongLine)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.LongLine)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.LongLine)) ∧ (¬(TopologyByExample.ScatteredSpace TopologyByExample.LongLine))
    ∧ (¬(DiscreteTopology TopologyByExample.LongLine)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LongLine)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LongLine)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LongLine) ∧ (¬(CompactSpace TopologyByExample.LongLine)) ∧
    (¬(ParacompactSpace TopologyByExample.LongLine)) := ⟨Shared00.fact133, Shared03.fact411,
    Shared03.fact410, Shared00.fact682, Shared00.fact673, Shared02.fact921, Shared02.fact922,
    Shared03.fact469, Shared03.fact430, Shared02.fact905, Shared03.fact439, Shared03.fact438,
    Shared03.fact1220, Shared03.fact420, Shared03.fact419, Shared03.fact418, fact1987, fact1988,
    Shared02.fact954, Shared02.fact908, Shared00.fact678, Shared00.fact680, Shared02.fact968,
    Shared00.fact130, Shared02.fact907, Shared02.fact906, Shared00.fact671, Shared03.fact449,
    Shared03.fact414, Shared03.fact472⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises653 : Core.studyRow (TopologyByExample.LongLine) = (fun i ↦ (134282751 :
    Nat).testBit i.val) :=
  Core.mk_realises 134282751 (dec_true Shared00.fact133) (dec_true Shared03.fact411) (dec_true
    Shared03.fact410) (dec_true Shared00.fact682) (dec_true Shared00.fact673) (dec_true
    Shared02.fact921) (dec_true Shared02.fact922) (dec_true Shared03.fact469) (dec_true
    Shared03.fact430) (dec_false Shared02.fact905) (dec_true Shared03.fact439) (dec_true
    Shared03.fact438) (dec_true Shared03.fact1220) (dec_true Shared03.fact420) (dec_true
    Shared03.fact419) (dec_true Shared03.fact418) (dec_false fact1987) (dec_false fact1988)
    (dec_false Shared02.fact954) (dec_false Shared02.fact908) (dec_false Shared00.fact678)
    (dec_false Shared00.fact680) (dec_false Shared02.fact968) (dec_false Shared00.fact130)
    (dec_false Shared02.fact907) (dec_false Shared02.fact906) (dec_false Shared00.fact671)
    (dec_true Shared03.fact449) (dec_false Shared03.fact414) (dec_false Shared03.fact472)

/-- Existence of the indicated topological profile. -/
theorem existsRow653 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134282751 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LongLine), inferInstance, realises653⟩
-- 000000000011011000100000000100: closed-extension(sum(indiscrete-pair, long-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness711 : (¬(T0Space (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.LongLine)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedExtension
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))))) :=
    ⟨fact1989, fact1991, fact1992, fact1993, fact1994, fact1995, fact1996, fact2001, fact2005,
    fact2006, fact2008, fact2007, fact2009, fact2011, fact2010, fact2012, fact2015, fact2017,
    fact1998, fact2018, fact2019, fact2020, fact2021, fact2023, fact2024, fact2025, fact2026,
    fact2030, fact2032, fact2033⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises711 : Core.studyRow (TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.LongLine))) = (fun i ↦ (134507520 : Nat).testBit i.val) :=
  Core.mk_realises 134507520 (dec_false fact1989) (dec_false fact1991) (dec_false fact1992)
    (dec_false fact1993) (dec_false fact1994) (dec_false fact1995) (dec_false fact1996) (dec_false
    fact2001) (dec_false fact2005) (dec_false fact2006) (dec_true fact2008) (dec_true fact2007)
    (dec_false fact2009) (dec_true fact2011) (dec_true fact2010) (dec_false fact2012) (dec_false
    fact2015) (dec_false fact2017) (dec_true fact1998) (dec_false fact2018) (dec_false fact2019)
    (dec_false fact2020) (dec_false fact2021) (dec_false fact2023) (dec_false fact2024) (dec_false
    fact2025) (dec_false fact2026) (dec_true fact2030) (dec_false fact2032) (dec_false fact2033)

/-- Existence of the indicated topological profile. -/
theorem existsRow711 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507520 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension ((WithTopology Bool ⊤) ⊕ (TopologyByExample.LongLine))),
    inferInstance, realises711⟩
-- 100000000011011000100000000100: closed-extension(long-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness712 : (T0Space (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))) ∧
    (¬(T1Space (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))))
    ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.LongLine)))) := ⟨Shared00.fact134,
    Shared00.fact135, Shared00.fact98, Shared00.fact118, Shared00.fact119, Shared00.fact107,
    Shared00.fact108, Shared00.fact105, Shared00.fact106, Shared00.fact125, Shared00.fact110,
    Shared00.fact109, Shared00.fact95, fact1870, fact1869, Shared00.fact123, fact2034, fact1874,
    Shared00.fact132, Shared00.fact137, Shared00.fact136, Shared00.fact138, Shared00.fact116,
    Shared00.fact131, Shared00.fact117, Shared00.fact99, Shared00.fact100, Shared00.fact115,
    Shared00.fact97, Shared00.fact124⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises712 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.LongLine)) = (fun i ↦ (134507521 : Nat).testBit i.val) :=
  Core.mk_realises 134507521 (dec_true Shared00.fact134) (dec_false Shared00.fact135) (dec_false
    Shared00.fact98) (dec_false Shared00.fact118) (dec_false Shared00.fact119) (dec_false
    Shared00.fact107) (dec_false Shared00.fact108) (dec_false Shared00.fact105) (dec_false
    Shared00.fact106) (dec_false Shared00.fact125) (dec_true Shared00.fact110) (dec_true
    Shared00.fact109) (dec_false Shared00.fact95) (dec_true fact1870) (dec_true fact1869)
    (dec_false Shared00.fact123) (dec_false fact2034) (dec_false fact1874) (dec_true
    Shared00.fact132) (dec_false Shared00.fact137) (dec_false Shared00.fact136) (dec_false
    Shared00.fact138) (dec_false Shared00.fact116) (dec_false Shared00.fact131) (dec_false
    Shared00.fact117) (dec_false Shared00.fact99) (dec_false Shared00.fact100) (dec_true
    Shared00.fact115) (dec_false Shared00.fact97) (dec_false Shared00.fact124)

/-- Existence of the indicated topological profile. -/
theorem existsRow712 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134507521 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.LongLine)), inferInstance, realises712⟩
-- 111111000000000000010000000100: wedge(mysior-space, pathless-cone(mysior-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness748 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Mysior) (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))))) := ⟨fact2035, fact2036, fact2037, fact2038, fact2039, fact2040,
    fact2041, fact2042, fact2043, fact2044, fact2045, fact2046, fact2047, fact2048, fact2049,
    fact2050, fact2051, fact2052, fact2053, fact2054, fact2055, fact2056, fact2057, fact2058,
    fact2059, fact2060, fact2061, fact2062, fact2063, fact2064⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises748 : Core.studyRow (TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior)
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) = (fun i ↦ (134742079 :
    Nat).testBit i.val) :=
  Core.mk_realises 134742079 (dec_true fact2035) (dec_true fact2036) (dec_true fact2037) (dec_true
    fact2038) (dec_true fact2039) (dec_true fact2040) (dec_false fact2041) (dec_false fact2042)
    (dec_false fact2043) (dec_false fact2044) (dec_false fact2045) (dec_false fact2046) (dec_false
    fact2047) (dec_false fact2048) (dec_false fact2049) (dec_false fact2050) (dec_false fact2051)
    (dec_false fact2052) (dec_false fact2053) (dec_true fact2054) (dec_false fact2055) (dec_false
    fact2056) (dec_false fact2057) (dec_false fact2058) (dec_false fact2059) (dec_false fact2060)
    (dec_false fact2061) (dec_true fact2062) (dec_false fact2063) (dec_false fact2064)

/-- Existence of the indicated topological profile. -/
theorem existsRow748 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742079 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Mysior) (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))), inferInstance, realises748⟩
-- 111000000010000000010000000100: pathless-cone(misra-e0)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness754 : (T0Space (TopologyByExample.PathlessCone (TopologyByExample.MisraE0))) ∧
    (T1Space (TopologyByExample.PathlessCone (TopologyByExample.MisraE0))) ∧ (T2Space
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0))) ∧ (¬(T25Space
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MisraE0)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)))) := ⟨fact2065, fact2066,
    fact2067, fact2068, fact2069, fact2070, fact2071, fact2072, fact2073, fact2074, fact2075,
    fact2079, fact2080, fact2081, fact2082, fact2083, fact2077, fact2084, fact2086, fact2076,
    fact2089, fact2090, fact2091, fact2092, fact2088, fact2093, fact2094, fact2095, fact2096,
    fact2097⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises754 : Core.studyRow (TopologyByExample.PathlessCone (TopologyByExample.MisraE0)) =
    (fun i ↦ (134743047 : Nat).testBit i.val) :=
  Core.mk_realises 134743047 (dec_true fact2065) (dec_true fact2066) (dec_true fact2067) (dec_false
    fact2068) (dec_false fact2069) (dec_false fact2070) (dec_false fact2071) (dec_false fact2072)
    (dec_false fact2073) (dec_false fact2074) (dec_true fact2075) (dec_false fact2079) (dec_false
    fact2080) (dec_false fact2081) (dec_false fact2082) (dec_false fact2083) (dec_false fact2077)
    (dec_false fact2084) (dec_false fact2086) (dec_true fact2076) (dec_false fact2089) (dec_false
    fact2090) (dec_false fact2091) (dec_false fact2092) (dec_false fact2088) (dec_false fact2093)
    (dec_false fact2094) (dec_true fact2095) (dec_false fact2096) (dec_false fact2097)

/-- Existence of the indicated topological profile. -/
theorem existsRow754 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743047 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.MisraE0)), inferInstance, realises754⟩
-- 111111000010000000010000000100: pathless-cone(mysior-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness758 : (T0Space (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧
    (T1Space (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧ (T2Space
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧ (T25Space
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))) ∧ (RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.Mysior)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.Mysior)))) := ⟨Shared03.fact999,
    Shared03.fact994, Shared03.fact1000, Shared03.fact1003, Shared03.fact979, Shared03.fact992,
    Shared03.fact974, Shared03.fact986, Shared03.fact972, Shared03.fact965, Shared03.fact975,
    Shared03.fact958, Shared03.fact959, Shared03.fact983, Shared03.fact984, Shared03.fact985,
    Shared03.fact956, fact2098, Shared03.fact997, Shared03.fact953, Shared03.fact995,
    Shared03.fact1001, Shared03.fact1004, Shared03.fact996, Shared03.fact977, Shared03.fact966,
    Shared03.fact967, fact1353, Shared03.fact962, Shared03.fact988⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises758 : Core.studyRow (TopologyByExample.PathlessCone (TopologyByExample.Mysior)) =
    (fun i ↦ (134743103 : Nat).testBit i.val) :=
  Core.mk_realises 134743103 (dec_true Shared03.fact999) (dec_true Shared03.fact994) (dec_true
    Shared03.fact1000) (dec_true Shared03.fact1003) (dec_true Shared03.fact979) (dec_true
    Shared03.fact992) (dec_false Shared03.fact974) (dec_false Shared03.fact986) (dec_false
    Shared03.fact972) (dec_false Shared03.fact965) (dec_true Shared03.fact975) (dec_false
    Shared03.fact958) (dec_false Shared03.fact959) (dec_false Shared03.fact983) (dec_false
    Shared03.fact984) (dec_false Shared03.fact985) (dec_false Shared03.fact956) (dec_false
    fact2098) (dec_false Shared03.fact997) (dec_true Shared03.fact953) (dec_false Shared03.fact995)
    (dec_false Shared03.fact1001) (dec_false Shared03.fact1004) (dec_false Shared03.fact996)
    (dec_false Shared03.fact977) (dec_false Shared03.fact966) (dec_false Shared03.fact967)
    (dec_true fact1353) (dec_false Shared03.fact962) (dec_false Shared03.fact988)

/-- Existence of the indicated topological profile. -/
theorem existsRow758 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743103 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.Mysior)), inferInstance, realises758⟩
-- 111111100010000000010000000100: pathless-cone(mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness759 : (T0Space (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace))) ∧
    (T1Space (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace))) ∧ (T2Space
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace))) ∧ (T25Space
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (RegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)))) := ⟨fact2099, fact2100, fact2101, fact2102, fact2103,
    fact2104, fact2105, fact2106, fact2107, fact2108, fact2109, fact2113, fact2114, fact2115,
    fact2116, fact2117, fact2111, fact2118, fact2120, fact2110, fact2123, fact2124, fact2125,
    fact2126, fact2122, fact2127, fact2128, fact2129, fact2130, fact2131⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises759 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.MADPsiSpace)) = (fun i ↦ (134743167 : Nat).testBit i.val) :=
  Core.mk_realises 134743167 (dec_true fact2099) (dec_true fact2100) (dec_true fact2101) (dec_true
    fact2102) (dec_true fact2103) (dec_true fact2104) (dec_true fact2105) (dec_false fact2106)
    (dec_false fact2107) (dec_false fact2108) (dec_true fact2109) (dec_false fact2113) (dec_false
    fact2114) (dec_false fact2115) (dec_false fact2116) (dec_false fact2117) (dec_false fact2111)
    (dec_false fact2118) (dec_false fact2120) (dec_true fact2110) (dec_false fact2123) (dec_false
    fact2124) (dec_false fact2125) (dec_false fact2126) (dec_false fact2122) (dec_false fact2127)
    (dec_false fact2128) (dec_true fact2129) (dec_false fact2130) (dec_false fact2131)

/-- Existence of the indicated topological profile. -/
theorem existsRow759 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743167 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.MADPsiSpace)), inferInstance, realises759⟩
-- 111111100000010000010000000100: sum(finite-discrete, long-lexicographic-product)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness769 : (T0Space ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct))) ∧ (T1Space
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct))) ∧ (T2Space ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (T25Space ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct))) ∧ (RegularSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(NormalSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(LocallyPathConnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct))))
    ∧ (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologyByExample.ScatteredSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.LongLexicographicProduct)))) := ⟨fact2132, fact2133, fact2134, fact2135,
    fact2136, fact2137, fact2138, fact2139, fact2140, fact2141, fact2143, fact2144, fact2145,
    fact2146, fact2147, fact2149, fact2150, fact2151, fact2152, fact2153, fact2155, fact2157,
    fact2159, fact2161, fact2163, fact2164, fact2165, fact2166, fact2167, fact2168⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises769 : Core.studyRow ((Bool) ⊕ (TopologyByExample.LongLexicographicProduct)) = (fun
    i ↦ (134750335 : Nat).testBit i.val) :=
  Core.mk_realises 134750335 (dec_true fact2132) (dec_true fact2133) (dec_true fact2134) (dec_true
    fact2135) (dec_true fact2136) (dec_true fact2137) (dec_true fact2138) (dec_false fact2139)
    (dec_false fact2140) (dec_false fact2141) (dec_false fact2143) (dec_false fact2144) (dec_false
    fact2145) (dec_true fact2146) (dec_false fact2147) (dec_false fact2149) (dec_false fact2150)
    (dec_false fact2151) (dec_false fact2152) (dec_true fact2153) (dec_false fact2155) (dec_false
    fact2157) (dec_false fact2159) (dec_false fact2161) (dec_false fact2163) (dec_false fact2164)
    (dec_false fact2165) (dec_true fact2166) (dec_false fact2167) (dec_false fact2168)

/-- Existence of the indicated topological profile. -/
theorem existsRow769 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750335 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.LongLexicographicProduct)), inferInstance, realises769⟩
-- 111111110000010000010000000100: sum( long-lexicographic-ray, product( lexicographic-hilbert-cube,
--   lexicographic-hilbert-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness770 : (T0Space ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (T1Space ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (T2Space ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (T25Space ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (RegularSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (CompletelyRegularSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (NormalSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(CompactSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) := ⟨fact2170, fact2171, fact2172, fact2174,
    fact2176, fact2177, fact2178, fact2179, fact2180, fact2181, fact2184, fact2185, fact2186,
    fact2187, fact2188, fact2190, fact2191, fact2193, fact2194, fact2195, fact2197, fact2199,
    fact2201, fact2203, fact2204, fact2205, fact2207, fact2208, fact2209, fact2210⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises770 : Core.studyRow ((TopologyByExample.LongLexicographicRay) ⊕
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube)))
    = (fun i ↦ (134750463 : Nat).testBit i.val) :=
  Core.mk_realises 134750463 (dec_true fact2170) (dec_true fact2171) (dec_true fact2172) (dec_true
    fact2174) (dec_true fact2176) (dec_true fact2177) (dec_true fact2178) (dec_true fact2179)
    (dec_false fact2180) (dec_false fact2181) (dec_false fact2184) (dec_false fact2185) (dec_false
    fact2186) (dec_true fact2187) (dec_false fact2188) (dec_false fact2190) (dec_false fact2191)
    (dec_false fact2193) (dec_false fact2194) (dec_true fact2195) (dec_false fact2197) (dec_false
    fact2199) (dec_false fact2201) (dec_false fact2203) (dec_false fact2204) (dec_false fact2205)
    (dec_false fact2207) (dec_true fact2208) (dec_false fact2209) (dec_false fact2210)

/-- Existence of the indicated topological profile. -/
theorem existsRow770 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750463 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLexicographicRay) ⊕ ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))), inferInstance, realises770⟩
-- 111111111000010000010000000100: sum(long-lexicographic-ray, long-lexicographic-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness771 : (T0Space ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (T1Space ((TopologyByExample.LongLexicographicRay)
    ⊕ (TopologyByExample.LongLexicographicRay))) ∧ (T2Space
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay))) ∧
    (T25Space ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay))) ∧
    (RegularSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay))) ∧
    (NormalSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay))) ∧ (¬(CompactSpace
    ((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)))) := ⟨fact2211, fact2212, fact2213, fact2214,
    fact2215, fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223,
    fact2224, fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2231, fact2232,
    fact2233, fact2234, fact2235, fact2236, fact2237, fact2238, fact2239, fact2240⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises771 : Core.studyRow ((TopologyByExample.LongLexicographicRay) ⊕
    (TopologyByExample.LongLexicographicRay)) = (fun i ↦ (134750719 : Nat).testBit i.val) :=
  Core.mk_realises 134750719 (dec_true fact2211) (dec_true fact2212) (dec_true fact2213) (dec_true
    fact2214) (dec_true fact2215) (dec_true fact2216) (dec_true fact2217) (dec_true fact2218)
    (dec_true fact2219) (dec_false fact2220) (dec_false fact2221) (dec_false fact2222) (dec_false
    fact2223) (dec_true fact2224) (dec_false fact2225) (dec_false fact2226) (dec_false fact2227)
    (dec_false fact2228) (dec_false fact2229) (dec_true fact2230) (dec_false fact2231) (dec_false
    fact2232) (dec_false fact2233) (dec_false fact2234) (dec_false fact2235) (dec_false fact2236)
    (dec_false fact2237) (dec_true fact2238) (dec_false fact2239) (dec_false fact2240)

/-- Existence of the indicated topological profile. -/
theorem existsRow771 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750719 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.LongLexicographicRay) ⊕ (TopologyByExample.LongLexicographicRay)),
    inferInstance, realises771⟩
-- 111111100010010000010000000100: long-lexicographic-product

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness779 : (T0Space TopologyByExample.LongLexicographicProduct) ∧ (T1Space
    TopologyByExample.LongLexicographicProduct) ∧ (T2Space
    TopologyByExample.LongLexicographicProduct) ∧ (T25Space
    TopologyByExample.LongLexicographicProduct) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.LongLexicographicProduct) ∧ (RegularSpace
    TopologyByExample.LongLexicographicProduct) ∧ (CompletelyRegularSpace
    TopologyByExample.LongLexicographicProduct) ∧ (¬(NormalSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (PreconnectedSpace
    TopologyByExample.LongLexicographicProduct) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (LocallyConnectedSpace
    TopologyByExample.LongLexicographicProduct) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LongLexicographicProduct) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(DiscreteTopology
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LongLexicographicProduct) ∧ (¬(CompactSpace
    TopologyByExample.LongLexicographicProduct)) ∧ (¬(ParacompactSpace
    TopologyByExample.LongLexicographicProduct)) := ⟨fact1753, fact1562, fact1757, fact1756,
    fact1760, fact1571, fact1570, fact1574, fact1576, fact1580, fact1582, fact1586, fact1588,
    fact1590, fact1592, fact2148, fact1584, fact2241, fact2243, fact1561, fact2154, fact2156,
    fact2158, fact2160, fact2162, fact1768, fact1775, fact1609, fact1612, fact1611⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises779 : Core.studyRow (TopologyByExample.LongLexicographicProduct) = (fun i ↦
    (134751359 : Nat).testBit i.val) :=
  Core.mk_realises 134751359 (dec_true fact1753) (dec_true fact1562) (dec_true fact1757) (dec_true
    fact1756) (dec_true fact1760) (dec_true fact1571) (dec_true fact1570) (dec_false fact1574)
    (dec_false fact1576) (dec_false fact1580) (dec_true fact1582) (dec_false fact1586) (dec_false
    fact1588) (dec_true fact1590) (dec_false fact1592) (dec_false fact2148) (dec_false fact1584)
    (dec_false fact2241) (dec_false fact2243) (dec_true fact1561) (dec_false fact2154) (dec_false
    fact2156) (dec_false fact2158) (dec_false fact2160) (dec_false fact2162) (dec_false fact1768)
    (dec_false fact1775) (dec_true fact1609) (dec_false fact1612) (dec_false fact1611)

/-- Existence of the indicated topological profile. -/
theorem existsRow779 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751359 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LongLexicographicProduct), inferInstance, realises779⟩
-- 111111110010010000010000000100: wedge( long-lexicographic-ray, product(
--   lexicographic-hilbert-cube, lexicographic-hilbert-cube))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness780 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))))
    ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))))) := ⟨fact2245, fact2246, fact2247, fact2248,
    fact2249, fact2250, fact2251, fact2252, fact2253, fact2254, fact2255, fact2256, fact2257,
    fact2258, fact2259, fact2260, fact2262, fact2263, fact2266, fact2267, fact2268, fact2269,
    fact2270, fact2271, fact2272, fact2273, fact2274, fact2275, fact2276, fact2277⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises780 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.LongLexicographicRay) ((TopologyByExample.LexicographicHilbertCube) ×
    (TopologyByExample.LexicographicHilbertCube))) = (fun i ↦ (134751487 : Nat).testBit i.val) :=
  Core.mk_realises 134751487 (dec_true fact2245) (dec_true fact2246) (dec_true fact2247) (dec_true
    fact2248) (dec_true fact2249) (dec_true fact2250) (dec_true fact2251) (dec_true fact2252)
    (dec_false fact2253) (dec_false fact2254) (dec_true fact2255) (dec_false fact2256) (dec_false
    fact2257) (dec_true fact2258) (dec_false fact2259) (dec_false fact2260) (dec_false fact2262)
    (dec_false fact2263) (dec_false fact2266) (dec_true fact2267) (dec_false fact2268) (dec_false
    fact2269) (dec_false fact2270) (dec_false fact2271) (dec_false fact2272) (dec_false fact2273)
    (dec_false fact2274) (dec_true fact2275) (dec_false fact2276) (dec_false fact2277)

/-- Existence of the indicated topological profile. -/
theorem existsRow780 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751487 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.LongLexicographicRay)
    ((TopologyByExample.LexicographicHilbertCube) × (TopologyByExample.LexicographicHilbertCube))),
    inferInstance, realises780⟩
-- 111111111010010000010000000100: long-lexicographic-ray

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness781 : (T0Space TopologyByExample.LongLexicographicRay) ∧ (T1Space
    TopologyByExample.LongLexicographicRay) ∧ (T2Space TopologyByExample.LongLexicographicRay) ∧
    (T25Space TopologyByExample.LongLexicographicRay) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.LongLexicographicRay) ∧
    (RegularSpace TopologyByExample.LongLexicographicRay) ∧ (CompletelyRegularSpace
    TopologyByExample.LongLexicographicRay) ∧ (NormalSpace TopologyByExample.LongLexicographicRay)
    ∧ (CompletelyNormalSpace TopologyByExample.LongLexicographicRay) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.LongLexicographicRay)) ∧ (PreconnectedSpace
    TopologyByExample.LongLexicographicRay) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (LocallyConnectedSpace
    TopologyByExample.LongLexicographicRay) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.LongLexicographicRay) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(DiscreteTopology
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.LongLexicographicRay)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.LongLexicographicRay) ∧ (¬(CompactSpace
    TopologyByExample.LongLexicographicRay)) ∧ (¬(ParacompactSpace
    TopologyByExample.LongLexicographicRay)) := ⟨fact2169, fact1616, fact1625, fact2173, fact2175,
    fact1627, fact1629, fact1632, fact1631, fact1635, fact1637, fact1642, fact1644, fact1646,
    fact1650, fact2189, fact2278, fact2279, fact2265, fact1615, fact2196, fact2198, fact2200,
    fact2202, fact1649, fact1648, fact2206, fact1667, fact1639, fact1670⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises781 : Core.studyRow (TopologyByExample.LongLexicographicRay) = (fun i ↦ (134751743
    : Nat).testBit i.val) :=
  Core.mk_realises 134751743 (dec_true fact2169) (dec_true fact1616) (dec_true fact1625) (dec_true
    fact2173) (dec_true fact2175) (dec_true fact1627) (dec_true fact1629) (dec_true fact1632)
    (dec_true fact1631) (dec_false fact1635) (dec_true fact1637) (dec_false fact1642) (dec_false
    fact1644) (dec_true fact1646) (dec_false fact1650) (dec_false fact2189) (dec_false fact2278)
    (dec_false fact2279) (dec_false fact2265) (dec_true fact1615) (dec_false fact2196) (dec_false
    fact2198) (dec_false fact2200) (dec_false fact2202) (dec_false fact1649) (dec_false fact1648)
    (dec_false fact2206) (dec_true fact1667) (dec_false fact1639) (dec_false fact1670)

/-- Existence of the indicated topological profile. -/
theorem existsRow781 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751743 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.LongLexicographicRay), inferInstance, realises781⟩
-- 111000000000000000011000000100: sum(rationals, misra-e0)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness821 : (T0Space ((ℚ) ⊕ (TopologyByExample.MisraE0))) ∧ (T1Space ((ℚ) ⊕
    (TopologyByExample.MisraE0))) ∧ (T2Space ((ℚ) ⊕ (TopologyByExample.MisraE0))) ∧ (¬(T25Space
    ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(RegularSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(CompletelyRegularSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧ (¬(NormalSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(CompletelyNormalSpace ((ℚ) ⊕ (TopologyByExample.MisraE0))))
    ∧ (¬(PerfectlyNormalSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0))))
    ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0))) ∧
    (TotallyDisconnectedSpace ((ℚ) ⊕ (TopologyByExample.MisraE0))) ∧ (¬(TotallySeparatedSpace ((ℚ)
    ⊕ (TopologyByExample.MisraE0)))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕ (TopologyByExample.MisraE0))) ∧
    (¬(CompactSpace ((ℚ) ⊕ (TopologyByExample.MisraE0)))) ∧ (¬(ParacompactSpace ((ℚ) ⊕
    (TopologyByExample.MisraE0)))) := ⟨fact2280, fact2281, fact2282, fact2283, fact2284, fact2285,
    fact2286, fact2287, fact2288, fact2289, fact2291, fact2292, fact2293, fact2294, fact2295,
    fact2296, fact2297, fact2298, fact2299, fact2300, fact2301, fact2302, fact2303, fact2304,
    fact2305, fact2306, fact2307, fact2308, fact2309, fact2310⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises821 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.MisraE0)) = (fun i ↦ (135790599 :
    Nat).testBit i.val) :=
  Core.mk_realises 135790599 (dec_true fact2280) (dec_true fact2281) (dec_true fact2282) (dec_false
    fact2283) (dec_false fact2284) (dec_false fact2285) (dec_false fact2286) (dec_false fact2287)
    (dec_false fact2288) (dec_false fact2289) (dec_false fact2291) (dec_false fact2292) (dec_false
    fact2293) (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_false fact2297)
    (dec_false fact2298) (dec_false fact2299) (dec_true fact2300) (dec_true fact2301) (dec_false
    fact2302) (dec_false fact2303) (dec_false fact2304) (dec_false fact2305) (dec_false fact2306)
    (dec_false fact2307) (dec_true fact2308) (dec_false fact2309) (dec_false fact2310)

/-- Existence of the indicated topological profile. -/
theorem existsRow821 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135790599 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.MisraE0)), inferInstance, realises821⟩
-- 111111000000000000011100000100: sum(mysior-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness831 : (T0Space ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (T25Space
    ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (RegularSpace ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(NormalSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.Mysior) ⊕
    (ℚ)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace ((TopologyByExample.Mysior) ⊕
    (ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.Mysior) ⊕
    (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Mysior) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.Mysior) ⊕ (ℚ)))) := ⟨fact2311, fact2312, fact2313,
    fact2314, fact2315, fact2316, fact2317, fact2318, fact2319, fact2320, fact2321, fact2322,
    fact2323, fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331,
    fact2332, fact2333, fact2334, fact2335, fact2336, fact2337, fact2338, fact2339, fact2340⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises831 : Core.studyRow ((TopologyByExample.Mysior) ⊕ (ℚ)) = (fun i ↦ (137887807 :
    Nat).testBit i.val) :=
  Core.mk_realises 137887807 (dec_true fact2311) (dec_true fact2312) (dec_true fact2313) (dec_true
    fact2314) (dec_true fact2315) (dec_true fact2316) (dec_false fact2317) (dec_false fact2318)
    (dec_false fact2319) (dec_false fact2320) (dec_false fact2321) (dec_false fact2322) (dec_false
    fact2323) (dec_false fact2324) (dec_false fact2325) (dec_false fact2326) (dec_false fact2327)
    (dec_false fact2328) (dec_false fact2329) (dec_true fact2330) (dec_true fact2331) (dec_true
    fact2332) (dec_false fact2333) (dec_false fact2334) (dec_false fact2335) (dec_false fact2336)
    (dec_false fact2337) (dec_true fact2338) (dec_false fact2339) (dec_false fact2340)

/-- Existence of the indicated topological profile. -/
theorem existsRow831 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137887807 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Mysior) ⊕ (ℚ)), inferInstance, realises831⟩
-- 000001100000000000000010000100: sum(indiscrete-pair, mad-psi-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness836 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (RegularSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(PreconnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool
    ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (ZeroDimensionalSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace))))
    ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace))) ∧ (¬(CompactSpace ((WithTopology
    Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.MADPsiSpace)))) := ⟨fact2341, fact2342, fact2343, fact2344, fact2345,
    fact2346, fact2347, fact2348, fact2349, fact2350, fact2351, fact2352, fact2353, fact2354,
    fact2355, fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363,
    fact2364, fact2365, fact2366, fact2367, fact2368, fact2369, fact2370⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises836 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)) =
    (fun i ↦ (138412128 : Nat).testBit i.val) :=
  Core.mk_realises 138412128 (dec_false fact2341) (dec_false fact2342) (dec_false fact2343)
    (dec_false fact2344) (dec_false fact2345) (dec_true fact2346) (dec_true fact2347) (dec_false
    fact2348) (dec_false fact2349) (dec_false fact2350) (dec_false fact2351) (dec_false fact2352)
    (dec_false fact2353) (dec_false fact2354) (dec_false fact2355) (dec_false fact2356) (dec_false
    fact2357) (dec_false fact2358) (dec_false fact2359) (dec_false fact2360) (dec_false fact2361)
    (dec_false fact2362) (dec_true fact2363) (dec_false fact2364) (dec_false fact2365) (dec_false
    fact2366) (dec_false fact2367) (dec_true fact2368) (dec_false fact2369) (dec_false fact2370)

/-- Existence of the indicated topological profile. -/
theorem existsRow836 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (138412128 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (TopologyByExample.MADPsiSpace)), inferInstance, realises836⟩
-- 111111100000000000011110000100: sum(mad-psi-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness840 : (T0Space ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧
    (T25Space ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧
    (RegularSpace ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (¬(NormalSpace ((TopologyByExample.MADPsiSpace) ⊕
    (ℚ)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (TotallySeparatedSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (ZeroDimensionalSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.MADPsiSpace) ⊕ (ℚ))) ∧ (¬(CompactSpace ((TopologyByExample.MADPsiSpace) ⊕
    (ℚ)))) ∧ (¬(ParacompactSpace ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)))) := ⟨fact2371, fact2372,
    fact2373, fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2380, fact2381,
    fact2382, fact2383, fact2384, fact2385, fact2386, fact2387, fact2388, fact2389, fact2390,
    fact2391, fact2392, fact2393, fact2394, fact2395, fact2396, fact2397, fact2398, fact2399,
    fact2400⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises840 : Core.studyRow ((TopologyByExample.MADPsiSpace) ⊕ (ℚ)) = (fun i ↦ (142082175
    : Nat).testBit i.val) :=
  Core.mk_realises 142082175 (dec_true fact2371) (dec_true fact2372) (dec_true fact2373) (dec_true
    fact2374) (dec_true fact2375) (dec_true fact2376) (dec_true fact2377) (dec_false fact2378)
    (dec_false fact2379) (dec_false fact2380) (dec_false fact2381) (dec_false fact2382) (dec_false
    fact2383) (dec_false fact2384) (dec_false fact2385) (dec_false fact2386) (dec_false fact2387)
    (dec_false fact2388) (dec_false fact2389) (dec_true fact2390) (dec_true fact2391) (dec_true
    fact2392) (dec_true fact2393) (dec_false fact2394) (dec_false fact2395) (dec_false fact2396)
    (dec_false fact2397) (dec_true fact2398) (dec_false fact2399) (dec_false fact2400)

/-- Existence of the indicated topological profile. -/
theorem existsRow840 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142082175 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.MADPsiSpace) ⊕ (ℚ)), inferInstance, realises840⟩
-- 111000000000000000011001000100: misra-e0

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness867 : (T0Space TopologyByExample.MisraE0) ∧ (T1Space TopologyByExample.MisraE0) ∧
    (T2Space TopologyByExample.MisraE0) ∧ (¬(T25Space TopologyByExample.MisraE0)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.MisraE0)) ∧ (¬(RegularSpace
    TopologyByExample.MisraE0)) ∧ (¬(CompletelyRegularSpace TopologyByExample.MisraE0)) ∧
    (¬(NormalSpace TopologyByExample.MisraE0)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.MisraE0)) ∧ (¬(PerfectlyNormalSpace TopologyByExample.MisraE0)) ∧
    (¬(PreconnectedSpace TopologyByExample.MisraE0)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.MisraE0)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.MisraE0)) ∧ (¬(LocallyConnectedSpace TopologyByExample.MisraE0)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.MisraE0)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.MisraE0)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.MisraE0)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.MisraE0)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.MisraE0)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.MisraE0) ∧
    (TotallyDisconnectedSpace TopologyByExample.MisraE0) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.MisraE0)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.MisraE0)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.MisraE0) ∧ (¬(DiscreteTopology
    TopologyByExample.MisraE0)) ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.MisraE0)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.MisraE0)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.MisraE0) ∧ (¬(CompactSpace
    TopologyByExample.MisraE0)) ∧ (¬(ParacompactSpace TopologyByExample.MisraE0)) := ⟨fact1, fact4,
    fact3, fact7, fact11, fact13, fact15, fact20, fact22, fact24, fact29, fact31, fact2401, fact37,
    fact39, fact1112, fact2402, fact2403, fact28, fact979, fact34, fact48, fact50, fact0, fact36,
    fact54, fact56, fact18, fact60, fact62⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises867 : Core.studyRow (TopologyByExample.MisraE0) = (fun i ↦ (144179207 :
    Nat).testBit i.val) :=
  Core.mk_realises 144179207 (dec_true fact1) (dec_true fact4) (dec_true fact3) (dec_false fact7)
    (dec_false fact11) (dec_false fact13) (dec_false fact15) (dec_false fact20) (dec_false fact22)
    (dec_false fact24) (dec_false fact29) (dec_false fact31) (dec_false fact2401) (dec_false
    fact37) (dec_false fact39) (dec_false fact1112) (dec_false fact2402) (dec_false fact2403)
    (dec_false fact28) (dec_true fact979) (dec_true fact34) (dec_false fact48) (dec_false fact50)
    (dec_true fact0) (dec_false fact36) (dec_false fact54) (dec_false fact56) (dec_true fact18)
    (dec_false fact60) (dec_false fact62)

/-- Existence of the indicated topological profile. -/
theorem existsRow867 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179207 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.MisraE0), inferInstance, realises867⟩
-- 111111000000000000011101000100: mysior-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness875 : (T0Space TopologyByExample.Mysior) ∧ (T1Space TopologyByExample.Mysior) ∧
    (T2Space TopologyByExample.Mysior) ∧ (T25Space TopologyByExample.Mysior) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.Mysior) ∧ (RegularSpace
    TopologyByExample.Mysior) ∧ (¬(CompletelyRegularSpace TopologyByExample.Mysior)) ∧
    (¬(NormalSpace TopologyByExample.Mysior)) ∧ (¬(CompletelyNormalSpace TopologyByExample.Mysior))
    ∧ (¬(PerfectlyNormalSpace TopologyByExample.Mysior)) ∧ (¬(PreconnectedSpace
    TopologyByExample.Mysior)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Mysior)) ∧ (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.Mysior))
    ∧ (¬(LocallyConnectedSpace TopologyByExample.Mysior)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.Mysior)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.Mysior)) ∧ (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Mysior)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Mysior)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Mysior)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Mysior) ∧
    (TotallyDisconnectedSpace TopologyByExample.Mysior) ∧ (TotallySeparatedSpace
    TopologyByExample.Mysior) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Mysior)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.Mysior) ∧ (¬(DiscreteTopology
    TopologyByExample.Mysior)) ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.Mysior)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.Mysior)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.Mysior) ∧ (¬(CompactSpace
    TopologyByExample.Mysior)) ∧ (¬(ParacompactSpace TopologyByExample.Mysior)) :=
    ⟨Shared03.fact998, Shared03.fact993, Shared03.fact954, Shared03.fact1002, Shared03.fact978,
    Shared03.fact991, Shared03.fact973, Shared03.fact970, Shared03.fact971, Shared03.fact964,
    Shared00.fact698, Shared00.fact707, fact1190, Shared03.fact982, Shared00.fact703,
    Shared00.fact701, fact2404, fact2405, Shared00.fact706, Shared03.fact952, Shared03.fact951,
    Shared03.fact950, Shared00.fact715, Shared00.fact700, Shared03.fact981, Shared00.fact687,
    Shared00.fact688, Shared03.fact969, Shared03.fact961, Shared03.fact987⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises875 : Core.studyRow (TopologyByExample.Mysior) = (fun i ↦ (146276415 :
    Nat).testBit i.val) :=
  Core.mk_realises 146276415 (dec_true Shared03.fact998) (dec_true Shared03.fact993) (dec_true
    Shared03.fact954) (dec_true Shared03.fact1002) (dec_true Shared03.fact978) (dec_true
    Shared03.fact991) (dec_false Shared03.fact973) (dec_false Shared03.fact970) (dec_false
    Shared03.fact971) (dec_false Shared03.fact964) (dec_false Shared00.fact698) (dec_false
    Shared00.fact707) (dec_false fact1190) (dec_false Shared03.fact982) (dec_false
    Shared00.fact703) (dec_false Shared00.fact701) (dec_false fact2404) (dec_false fact2405)
    (dec_false Shared00.fact706) (dec_true Shared03.fact952) (dec_true Shared03.fact951) (dec_true
    Shared03.fact950) (dec_false Shared00.fact715) (dec_true Shared00.fact700) (dec_false
    Shared03.fact981) (dec_false Shared00.fact687) (dec_false Shared00.fact688) (dec_true
    Shared03.fact969) (dec_false Shared03.fact961) (dec_false Shared03.fact987)

/-- Existence of the indicated topological profile. -/
theorem existsRow875 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (146276415 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Mysior), inferInstance, realises875⟩
-- 111111100000000000011111000100: mad-psi-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness878 : (T0Space TopologyByExample.MADPsiSpace) ∧ (T1Space
    TopologyByExample.MADPsiSpace) ∧ (T2Space TopologyByExample.MADPsiSpace) ∧ (T25Space
    TopologyByExample.MADPsiSpace) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.MADPsiSpace) ∧ (RegularSpace TopologyByExample.MADPsiSpace) ∧
    (CompletelyRegularSpace TopologyByExample.MADPsiSpace) ∧ (¬(NormalSpace
    TopologyByExample.MADPsiSpace)) ∧ (¬(CompletelyNormalSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.MADPsiSpace)) ∧ (¬(PreconnectedSpace
    TopologyByExample.MADPsiSpace)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.MADPsiSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.MADPsiSpace)) ∧ (¬(LocallyConnectedSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.MADPsiSpace)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.MADPsiSpace)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.MADPsiSpace) ∧
    (TotallyDisconnectedSpace TopologyByExample.MADPsiSpace) ∧ (TotallySeparatedSpace
    TopologyByExample.MADPsiSpace) ∧ (ZeroDimensionalSpace TopologyByExample.MADPsiSpace) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.MADPsiSpace) ∧ (¬(DiscreteTopology
    TopologyByExample.MADPsiSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.MADPsiSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.MADPsiSpace)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.MADPsiSpace) ∧ (¬(CompactSpace TopologyByExample.MADPsiSpace)) ∧
    (¬(ParacompactSpace TopologyByExample.MADPsiSpace)) := ⟨Shared02.fact637, Shared02.fact645,
    Shared02.fact630, Shared02.fact649, Shared02.fact638, Shared02.fact644, Shared02.fact625,
    Shared02.fact622, Shared02.fact623, Shared02.fact618, fact1270, fact1272, fact1275,
    Shared02.fact640, Shared02.fact641, Shared02.fact639, fact2406, fact2407, fact2409,
    Shared02.fact647, Shared02.fact646, Shared02.fact648, Shared02.fact624, Shared02.fact636,
    Shared02.fact629, Shared02.fact619, Shared02.fact620, Shared02.fact621, Shared02.fact616,
    Shared02.fact642⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises878 : Core.studyRow (TopologyByExample.MADPsiSpace) = (fun i ↦ (150470783 :
    Nat).testBit i.val) :=
  Core.mk_realises 150470783 (dec_true Shared02.fact637) (dec_true Shared02.fact645) (dec_true
    Shared02.fact630) (dec_true Shared02.fact649) (dec_true Shared02.fact638) (dec_true
    Shared02.fact644) (dec_true Shared02.fact625) (dec_false Shared02.fact622) (dec_false
    Shared02.fact623) (dec_false Shared02.fact618) (dec_false fact1270) (dec_false fact1272)
    (dec_false fact1275) (dec_false Shared02.fact640) (dec_false Shared02.fact641) (dec_false
    Shared02.fact639) (dec_false fact2406) (dec_false fact2407) (dec_false fact2409) (dec_true
    Shared02.fact647) (dec_true Shared02.fact646) (dec_true Shared02.fact648) (dec_true
    Shared02.fact624) (dec_true Shared02.fact636) (dec_false Shared02.fact629) (dec_false
    Shared02.fact619) (dec_false Shared02.fact620) (dec_true Shared02.fact621) (dec_false
    Shared02.fact616) (dec_false Shared02.fact642)

/-- Existence of the indicated topological profile. -/
theorem existsRow878 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (150470783 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.MADPsiSpace), inferInstance, realises878⟩
-- 000000011011000000000000000101: wedge( open-extension( sum( appert-space, nested-interval)),
--   butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness914 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))
    (TopologyByExample.Butterfly))) := ⟨fact2413, fact2418, fact2420, fact2422, fact2424, fact2426,
    fact2428, fact2430, fact2433, fact2435, fact2437, fact2439, fact2445, fact2448, fact2451,
    fact2454, fact2456, fact2458, fact2455, fact2459, fact2460, fact2461, fact2462, fact2463,
    fact2464, fact2465, fact2466, fact2469, fact2470, fact2472⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises914 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))) (TopologyByExample.Butterfly)) = (fun i ↦ (671092096 : Nat).testBit
    i.val) :=
  Core.mk_realises 671092096 (dec_false fact2413) (dec_false fact2418) (dec_false fact2420)
    (dec_false fact2422) (dec_false fact2424) (dec_false fact2426) (dec_false fact2428) (dec_true
    fact2430) (dec_true fact2433) (dec_false fact2435) (dec_true fact2437) (dec_true fact2439)
    (dec_false fact2445) (dec_false fact2448) (dec_false fact2451) (dec_false fact2454) (dec_false
    fact2456) (dec_false fact2458) (dec_false fact2455) (dec_false fact2459) (dec_false fact2460)
    (dec_false fact2461) (dec_false fact2462) (dec_false fact2463) (dec_false fact2464) (dec_false
    fact2465) (dec_false fact2466) (dec_true fact2469) (dec_false fact2470) (dec_true fact2472)

/-- Existence of the indicated topological profile. -/
theorem existsRow914 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671092096 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((TopologyByExample.Appert)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) (TopologyByExample.Butterfly)),
    inferInstance, realises914⟩
-- 000001111000010000000000000111: sum(long-circle, indiscrete-loop-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1221 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (NormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) :=
    ⟨fact2473, fact2474, fact2475, fact2476, fact2477, fact2478, fact2479, fact2480, fact2481,
    fact2482, fact2484, fact2485, fact2486, fact2487, fact2488, fact2489, fact2490, fact2491,
    fact2492, fact2493, fact2494, fact2495, fact2496, fact2497, fact2498, fact2499, fact2500,
    fact2501, fact2502, fact2503⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1221 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (939532768 : Nat).testBit i.val) :=
  Core.mk_realises 939532768 (dec_false fact2473) (dec_false fact2474) (dec_false fact2475)
    (dec_false fact2476) (dec_false fact2477) (dec_true fact2478) (dec_true fact2479) (dec_true
    fact2480) (dec_true fact2481) (dec_false fact2482) (dec_false fact2484) (dec_false fact2485)
    (dec_false fact2486) (dec_true fact2487) (dec_false fact2488) (dec_false fact2489) (dec_false
    fact2490) (dec_false fact2491) (dec_false fact2492) (dec_false fact2493) (dec_false fact2494)
    (dec_false fact2495) (dec_false fact2496) (dec_false fact2497) (dec_false fact2498) (dec_false
    fact2499) (dec_false fact2500) (dec_true fact2501) (dec_true fact2502) (dec_true fact2503)

/-- Existence of the indicated topological profile. -/
theorem existsRow1221 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532768 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises1221⟩
-- 111111111000010000000000000111: sum(long-circle, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1222 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (T2Space ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (T25Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (ParacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay))) :=
    ⟨fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2511, fact2512,
    fact2513, fact2514, fact2515, fact2516, fact2517, fact2518, fact2519, fact2520, fact2522,
    fact2523, fact2521, fact2524, fact2525, fact2526, fact2527, fact2528, fact2529, fact2530,
    fact2531, fact2532, fact2533⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1222 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (939532799 : Nat).testBit i.val) :=
  Core.mk_realises 939532799 (dec_true fact2504) (dec_true fact2505) (dec_true fact2506) (dec_true
    fact2507) (dec_true fact2508) (dec_true fact2509) (dec_true fact2510) (dec_true fact2511)
    (dec_true fact2512) (dec_false fact2513) (dec_false fact2514) (dec_false fact2515) (dec_false
    fact2516) (dec_true fact2517) (dec_false fact2518) (dec_false fact2519) (dec_false fact2520)
    (dec_false fact2522) (dec_false fact2523) (dec_false fact2521) (dec_false fact2524) (dec_false
    fact2525) (dec_false fact2526) (dec_false fact2527) (dec_false fact2528) (dec_false fact2529)
    (dec_false fact2530) (dec_true fact2531) (dec_true fact2532) (dec_true fact2533)

/-- Existence of the indicated topological profile. -/
theorem existsRow1222 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532799 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (OnePoint TopologyByExample.OpenLongRay)),
    inferInstance, realises1222⟩
-- 000000011011010000000000000111: indiscrete-tail-blowup(open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1240 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2534, fact2535, fact2539, fact2540,
    fact2541, fact2538, fact2542, fact2543, fact2544, fact2545, fact2546, fact2547, fact2548,
    fact2549, fact2550, fact2551, fact2552, fact2553, fact2554, fact2555, fact2556, fact2557,
    fact2558, fact2559, fact2560, fact2561, fact2562, fact2563, fact2564, fact2565⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1240 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (939535744 : Nat).testBit i.val) :=
  Core.mk_realises 939535744 (dec_false fact2534) (dec_false fact2535) (dec_false fact2539)
    (dec_false fact2540) (dec_false fact2541) (dec_false fact2538) (dec_false fact2542) (dec_true
    fact2543) (dec_true fact2544) (dec_false fact2545) (dec_true fact2546) (dec_true fact2547)
    (dec_false fact2548) (dec_true fact2549) (dec_false fact2550) (dec_false fact2551) (dec_false
    fact2552) (dec_false fact2553) (dec_false fact2554) (dec_false fact2555) (dec_false fact2556)
    (dec_false fact2557) (dec_false fact2558) (dec_false fact2559) (dec_false fact2560) (dec_false
    fact2561) (dec_false fact2562) (dec_true fact2563) (dec_true fact2564) (dec_true fact2565)

/-- Existence of the indicated topological profile. -/
theorem existsRow1240 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535744 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises1240⟩
-- 000001111011010000000000000111: indiscrete-tail-blowup(long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1242 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))) ∧
    (CompactSpace (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (OnePoint TopologyByExample.OpenLongRay))) := ⟨Shared02.fact508, Shared02.fact511,
    Shared02.fact495, Shared02.fact496, Shared02.fact497, Shared02.fact507, Shared02.fact489,
    Shared02.fact503, Shared02.fact487, Shared02.fact501, Shared02.fact490, Shared02.fact494,
    Shared02.fact482, Shared02.fact484, Shared02.fact485, Shared02.fact500, Shared02.fact483,
    Shared02.fact499, Shared02.fact510, Shared02.fact512, Shared02.fact513, Shared02.fact514,
    Shared02.fact492, Shared02.fact509, Shared02.fact493, Shared02.fact502, Shared02.fact486,
    Shared02.fact491, fact2566, Shared02.fact505⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1242 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (939535840 : Nat).testBit i.val) :=
  Core.mk_realises 939535840 (dec_false Shared02.fact508) (dec_false Shared02.fact511) (dec_false
    Shared02.fact495) (dec_false Shared02.fact496) (dec_false Shared02.fact497) (dec_true
    Shared02.fact507) (dec_true Shared02.fact489) (dec_true Shared02.fact503) (dec_true
    Shared02.fact487) (dec_false Shared02.fact501) (dec_true Shared02.fact490) (dec_true
    Shared02.fact494) (dec_false Shared02.fact482) (dec_true Shared02.fact484) (dec_false
    Shared02.fact485) (dec_false Shared02.fact500) (dec_false Shared02.fact483) (dec_false
    Shared02.fact499) (dec_false Shared02.fact510) (dec_false Shared02.fact512) (dec_false
    Shared02.fact513) (dec_false Shared02.fact514) (dec_false Shared02.fact492) (dec_false
    Shared02.fact509) (dec_false Shared02.fact493) (dec_false Shared02.fact502) (dec_false
    Shared02.fact486) (dec_true Shared02.fact491) (dec_true fact2566) (dec_true Shared02.fact505)

/-- Existence of the indicated topological profile. -/
theorem existsRow1242 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535840 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay)),
    inferInstance, realises1242⟩
-- 000000011011110000000000000111: indiscrete-loop-blowup(open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1250 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2567, fact2568, fact2571, fact2572,
    fact2573, fact2570, fact2574, fact2575, fact2576, fact2577, fact2578, fact2579, fact2580,
    fact2581, fact2582, fact2583, fact2584, fact2585, fact2586, fact2587, fact2588, fact2589,
    fact2590, fact2591, fact2592, fact2593, fact2594, fact2595, fact2596, fact2597⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1250 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (939539840 : Nat).testBit i.val) :=
  Core.mk_realises 939539840 (dec_false fact2567) (dec_false fact2568) (dec_false fact2571)
    (dec_false fact2572) (dec_false fact2573) (dec_false fact2570) (dec_false fact2574) (dec_true
    fact2575) (dec_true fact2576) (dec_false fact2577) (dec_true fact2578) (dec_true fact2579)
    (dec_true fact2580) (dec_true fact2581) (dec_false fact2582) (dec_false fact2583) (dec_false
    fact2584) (dec_false fact2585) (dec_false fact2586) (dec_false fact2587) (dec_false fact2588)
    (dec_false fact2589) (dec_false fact2590) (dec_false fact2591) (dec_false fact2592) (dec_false
    fact2593) (dec_false fact2594) (dec_true fact2595) (dec_true fact2596) (dec_true fact2597)

/-- Existence of the indicated topological profile. -/
theorem existsRow1250 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539840 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises1250⟩
-- 100000011011110000000000000111: wedge(long-circle, open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1251 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2598,
    fact2599, fact2600, fact2601, fact2602, fact2603, fact2604, fact2605, fact2606, fact2607,
    fact2608, fact2609, fact2610, fact2611, fact2612, fact2613, fact2614, fact2615, fact2616,
    fact2617, fact2618, fact2619, fact2620, fact2621, fact2622, fact2623, fact2624, fact2625,
    fact2626, fact2627⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1251 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (939539841 : Nat).testBit i.val) :=
  Core.mk_realises 939539841 (dec_true fact2598) (dec_false fact2599) (dec_false fact2600)
    (dec_false fact2601) (dec_false fact2602) (dec_false fact2603) (dec_false fact2604) (dec_true
    fact2605) (dec_true fact2606) (dec_false fact2607) (dec_true fact2608) (dec_true fact2609)
    (dec_true fact2610) (dec_true fact2611) (dec_false fact2612) (dec_false fact2613) (dec_false
    fact2614) (dec_false fact2615) (dec_false fact2616) (dec_false fact2617) (dec_false fact2618)
    (dec_false fact2619) (dec_false fact2620) (dec_false fact2621) (dec_false fact2622) (dec_false
    fact2623) (dec_false fact2624) (dec_true fact2625) (dec_true fact2626) (dec_true fact2627)

/-- Existence of the indicated topological profile. -/
theorem existsRow1251 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539841 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises1251⟩
-- 111111111011110000000000000111: long-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1253 : (T0Space (OnePoint TopologyByExample.OpenLongRay)) ∧ (T1Space (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (T2Space (OnePoint TopologyByExample.OpenLongRay)) ∧
    (T25Space (OnePoint TopologyByExample.OpenLongRay)) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (OnePoint TopologyByExample.OpenLongRay)) ∧
    (RegularSpace (OnePoint TopologyByExample.OpenLongRay)) ∧ (CompletelyRegularSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (NormalSpace (OnePoint TopologyByExample.OpenLongRay)) ∧
    (CompletelyNormalSpace (OnePoint TopologyByExample.OpenLongRay)) ∧ (¬(PerfectlyNormalSpace
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (PreconnectedSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (TopologyByExample.PathPreconnectedSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (TopologyByExample.ArcConnectedSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (LocallyConnectedSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (¬(LocallyPathConnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.BiconnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.HasDispersionPoint (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TotallyDisconnectedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TotallySeparatedSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(ZeroDimensionalSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.ScatteredSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(DiscreteTopology (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologicalSpace.MetrizableSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.CountablyMetacompactSpace (OnePoint
    TopologyByExample.OpenLongRay)) ∧ (CompactSpace (OnePoint TopologyByExample.OpenLongRay)) ∧
    (ParacompactSpace (OnePoint TopologyByExample.OpenLongRay)) := ⟨Shared03.fact941,
    Shared00.fact657, Shared01.fact890, Shared00.fact666, Shared00.fact636, Shared02.fact506,
    Shared02.fact488, Shared03.fact468, Shared03.fact429, Shared03.fact464, Shared03.fact437,
    Shared03.fact455, Shared03.fact454, Shared03.fact417, Shared03.fact423, Shared03.fact923,
    fact2628, Shared00.fact640, Shared00.fact655, Shared00.fact663, Shared00.fact660,
    Shared00.fact665, Shared00.fact669, Shared03.fact937, Shared00.fact632, Shared00.fact645,
    Shared00.fact617, Shared03.fact445, Shared03.fact442, Shared02.fact504⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1253 : Core.studyRow (OnePoint TopologyByExample.OpenLongRay) = (fun i ↦
    (939539967 : Nat).testBit i.val) :=
  Core.mk_realises 939539967 (dec_true Shared03.fact941) (dec_true Shared00.fact657) (dec_true
    Shared01.fact890) (dec_true Shared00.fact666) (dec_true Shared00.fact636) (dec_true
    Shared02.fact506) (dec_true Shared02.fact488) (dec_true Shared03.fact468) (dec_true
    Shared03.fact429) (dec_false Shared03.fact464) (dec_true Shared03.fact437) (dec_true
    Shared03.fact455) (dec_true Shared03.fact454) (dec_true Shared03.fact417) (dec_false
    Shared03.fact423) (dec_false Shared03.fact923) (dec_false fact2628) (dec_false
    Shared00.fact640) (dec_false Shared00.fact655) (dec_false Shared00.fact663) (dec_false
    Shared00.fact660) (dec_false Shared00.fact665) (dec_false Shared00.fact669) (dec_false
    Shared03.fact937) (dec_false Shared00.fact632) (dec_false Shared00.fact645) (dec_false
    Shared00.fact617) (dec_true Shared03.fact445) (dec_true Shared03.fact442) (dec_true
    Shared02.fact504)

/-- Existence of the indicated topological profile. -/
theorem existsRow1253 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539967 : Nat).testBit i.val) :=
  ⟨(OnePoint TopologyByExample.OpenLongRay), inferInstance, realises1253⟩
-- 000000011011000000100000000111: open-extension(sum(appert-space, nested-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1320 : (¬(T0Space (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) := ⟨fact2412, fact2417, fact2419, fact2421,
    fact2423, fact2425, fact2427, fact2429, fact2432, fact2434, fact2436, fact2438, fact2444,
    fact2447, fact2450, fact2453, fact2631, fact2633, fact2634, fact2635, fact2636, fact2637,
    fact2638, fact2640, fact2442, fact2641, fact2642, fact2468, fact2643, fact2471⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1320 : Core.studyRow (TopologyByExample.OpenExtension ((TopologyByExample.Appert)
    ⊕ (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) = (fun i ↦ (939789696 : Nat).testBit i.val)
    :=
  Core.mk_realises 939789696 (dec_false fact2412) (dec_false fact2417) (dec_false fact2419)
    (dec_false fact2421) (dec_false fact2423) (dec_false fact2425) (dec_false fact2427) (dec_true
    fact2429) (dec_true fact2432) (dec_false fact2434) (dec_true fact2436) (dec_true fact2438)
    (dec_false fact2444) (dec_false fact2447) (dec_false fact2450) (dec_false fact2453) (dec_false
    fact2631) (dec_false fact2633) (dec_true fact2634) (dec_false fact2635) (dec_false fact2636)
    (dec_false fact2637) (dec_false fact2638) (dec_false fact2640) (dec_false fact2442) (dec_false
    fact2641) (dec_false fact2642) (dec_true fact2468) (dec_true fact2643) (dec_true fact2471)

/-- Existence of the indicated topological profile. -/
theorem existsRow1320 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789696 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension ((TopologyByExample.Appert) ⊕ (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤))), inferInstance, realises1320⟩
-- 000000011011110000100000000111: open-extension(indiscrete-loop-blowup(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1344 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(T25Space (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (NormalSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2644, fact2645, fact2646, fact2647,
    fact2648, fact2649, fact2650, fact2651, fact2652, fact2653, fact2654, fact2655, fact2656,
    fact2657, fact2658, fact2659, fact2660, fact2661, fact2662, fact2663, fact2664, fact2665,
    fact2666, fact2667, fact2668, fact2669, fact2670, fact2672, fact2673, fact2674⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1344 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.OpenLongRay))) = (fun i ↦
    (939801984 : Nat).testBit i.val) :=
  Core.mk_realises 939801984 (dec_false fact2644) (dec_false fact2645) (dec_false fact2646)
    (dec_false fact2647) (dec_false fact2648) (dec_false fact2649) (dec_false fact2650) (dec_true
    fact2651) (dec_true fact2652) (dec_false fact2653) (dec_true fact2654) (dec_true fact2655)
    (dec_true fact2656) (dec_true fact2657) (dec_false fact2658) (dec_false fact2659) (dec_false
    fact2660) (dec_false fact2661) (dec_true fact2662) (dec_false fact2663) (dec_false fact2664)
    (dec_false fact2665) (dec_false fact2666) (dec_false fact2667) (dec_false fact2668) (dec_false
    fact2669) (dec_false fact2670) (dec_true fact2672) (dec_true fact2673) (dec_true fact2674)

/-- Existence of the indicated topological profile. -/
theorem existsRow1344 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801984 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.OpenLongRay))), inferInstance, realises1344⟩
-- 100000011011110000100000000111: open-extension(long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1345 : (T0Space (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(T1Space (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (NormalSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))
    ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))) :=
    ⟨Shared03.fact942, Shared03.fact943, Shared03.fact944, Shared03.fact948, Shared03.fact921,
    Shared03.fact932, Shared03.fact916, Shared03.fact928, Shared03.fact915, Shared03.fact931,
    Shared03.fact917, Shared03.fact930, Shared03.fact911, Shared03.fact925, Shared03.fact926,
    Shared03.fact924, fact2675, fact861, Shared03.fact939, Shared03.fact946, Shared03.fact945,
    Shared03.fact947, Shared03.fact949, Shared03.fact938, Shared03.fact920, Shared03.fact927,
    Shared03.fact914, Shared03.fact919, Shared03.fact912, Shared03.fact929⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1345 : Core.studyRow (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (939801985 : Nat).testBit i.val) :=
  Core.mk_realises 939801985 (dec_true Shared03.fact942) (dec_false Shared03.fact943) (dec_false
    Shared03.fact944) (dec_false Shared03.fact948) (dec_false Shared03.fact921) (dec_false
    Shared03.fact932) (dec_false Shared03.fact916) (dec_true Shared03.fact928) (dec_true
    Shared03.fact915) (dec_false Shared03.fact931) (dec_true Shared03.fact917) (dec_true
    Shared03.fact930) (dec_true Shared03.fact911) (dec_true Shared03.fact925) (dec_false
    Shared03.fact926) (dec_false Shared03.fact924) (dec_false fact2675) (dec_false fact861)
    (dec_true Shared03.fact939) (dec_false Shared03.fact946) (dec_false Shared03.fact945)
    (dec_false Shared03.fact947) (dec_false Shared03.fact949) (dec_false Shared03.fact938)
    (dec_false Shared03.fact920) (dec_false Shared03.fact927) (dec_false Shared03.fact914)
    (dec_true Shared03.fact919) (dec_true Shared03.fact912) (dec_true Shared03.fact929)

/-- Existence of the indicated topological profile. -/
theorem existsRow1345 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801985 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)), inferInstance,
    realises1345⟩
-- 000000011011011000100000000111: open-extension(nested-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1351 : (¬(T0Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T1Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(RegularSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (NormalSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (LocallyConnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology
    Bool ⊤))) ∧ (LocallyPathConnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ
    × WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper
    ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool
    ⊤))) := ⟨fact2676, fact2677, fact2678, fact2679, fact2680, fact2681, fact2682, fact2683,
    fact2684, fact2685, fact2686, fact2687, fact2691, fact2692, fact2693, fact2694, fact2695,
    fact2696, fact2697, fact2698, fact2699, fact2700, fact2701, fact2702, fact2689, fact2703,
    fact2704, fact2706, fact2707, fact2708⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1351 : Core.studyRow (TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ ×
    WithTopology Bool ⊤)) = (fun i ↦ (939814272 : Nat).testBit i.val) :=
  Core.mk_realises 939814272 (dec_false fact2676) (dec_false fact2677) (dec_false fact2678)
    (dec_false fact2679) (dec_false fact2680) (dec_false fact2681) (dec_false fact2682) (dec_true
    fact2683) (dec_true fact2684) (dec_false fact2685) (dec_true fact2686) (dec_true fact2687)
    (dec_false fact2691) (dec_true fact2692) (dec_true fact2693) (dec_false fact2694) (dec_false
    fact2695) (dec_false fact2696) (dec_true fact2697) (dec_false fact2698) (dec_false fact2699)
    (dec_false fact2700) (dec_false fact2701) (dec_false fact2702) (dec_false fact2689) (dec_false
    fact2703) (dec_false fact2704) (dec_true fact2706) (dec_true fact2707) (dec_true fact2708)

/-- Existence of the indicated topological profile. -/
theorem existsRow1351 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939814272 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (Topology.WithUpper ℕᵒᵈ × WithTopology Bool ⊤)), inferInstance,
    realises1351⟩
-- 100000010011000000100001000111: open-extension(open-extension(mad-psi-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1419 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace)))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace)))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace)))) := ⟨fact2710, fact2732,
    fact2731, fact2733, fact2739, fact2740, fact2746, fact2747, fact2749, fact2750, fact2751,
    fact2752, fact2753, fact2755, fact2757, fact2759, fact2763, fact2762, fact2734, fact2764,
    fact2766, fact2767, fact2768, fact2723, fact2765, fact2771, fact2772, fact2774, fact2721,
    fact2775⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1419 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.MADPsiSpace))) = (fun i ↦ (948178049 :
    Nat).testBit i.val) :=
  Core.mk_realises 948178049 (dec_true fact2710) (dec_false fact2732) (dec_false fact2731)
    (dec_false fact2733) (dec_false fact2739) (dec_false fact2740) (dec_false fact2746) (dec_true
    fact2747) (dec_false fact2749) (dec_false fact2750) (dec_true fact2751) (dec_true fact2752)
    (dec_false fact2753) (dec_false fact2755) (dec_false fact2757) (dec_false fact2759) (dec_false
    fact2763) (dec_false fact2762) (dec_true fact2734) (dec_false fact2764) (dec_false fact2766)
    (dec_false fact2767) (dec_false fact2768) (dec_true fact2723) (dec_false fact2765) (dec_false
    fact2771) (dec_false fact2772) (dec_true fact2774) (dec_true fact2721) (dec_true fact2775)

/-- Existence of the indicated topological profile. -/
theorem existsRow1419 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948178049 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.MADPsiSpace))), inferInstance, realises1419⟩
-- 100000010011000011100001000111: open-extension(mysior-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1429 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.Mysior))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))
    ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.Mysior)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.Mysior))) := ⟨fact2776, fact2777, fact2778, fact2779, fact2780, fact2781,
    fact2782, fact2783, fact2784, fact2785, fact2786, fact2787, fact2788, fact2789, fact2790,
    fact2791, fact2793, fact2792, fact2794, fact2795, fact2796, fact2797, fact2798, fact2799,
    fact2800, fact2801, fact2802, fact2804, fact2805, fact2806⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1429 : Core.studyRow (TopologyByExample.OpenExtension (TopologyByExample.Mysior))
    = (fun i ↦ (948374657 : Nat).testBit i.val) :=
  Core.mk_realises 948374657 (dec_true fact2776) (dec_false fact2777) (dec_false fact2778)
    (dec_false fact2779) (dec_false fact2780) (dec_false fact2781) (dec_false fact2782) (dec_true
    fact2783) (dec_false fact2784) (dec_false fact2785) (dec_true fact2786) (dec_true fact2787)
    (dec_false fact2788) (dec_false fact2789) (dec_false fact2790) (dec_false fact2791) (dec_true
    fact2793) (dec_true fact2792) (dec_true fact2794) (dec_false fact2795) (dec_false fact2796)
    (dec_false fact2797) (dec_false fact2798) (dec_true fact2799) (dec_false fact2800) (dec_false
    fact2801) (dec_false fact2802) (dec_true fact2804) (dec_true fact2805) (dec_true fact2806)

/-- Existence of the indicated topological profile. -/
theorem existsRow1429 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948374657 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.Mysior)), inferInstance, realises1429⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard09
