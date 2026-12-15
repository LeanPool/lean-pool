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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
public import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
public import LeanPool.TopologyByExample.Spaces.HewittCondensedRudinArc
public import LeanPool.TopologyByExample.Spaces.HewittTPDRudinBernstein
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittBernsteinTPD
public import LeanPool.TopologyByExample.Spaces.KModifiedHewittCorkscrew
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KhalimskySequenceInterval
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NovakCompleteNormal
public import LeanPool.TopologyByExample.Spaces.NovakPair
public import LeanPool.TopologyByExample.Spaces.NovakProperties
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart01
public import LeanPool.TopologyByExample.Spaces.RudinPart02
public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import LeanPool.TopologyByExample.Spaces.RudinPart04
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard07.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Existence of the indicated topological profile. -/
theorem existsRow678 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134487055 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedComb)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises678⟩
-- 000000000010010000100000000100: product(indiscrete-pair, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness685 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) := ⟨fact1578, fact1579, fact1580, fact1581, fact1582,
    fact1583, fact1584, fact1585, fact1586, fact1587, fact1588, fact1589, fact1590, fact1591,
    fact1592, fact1593, fact1594, fact1595, fact1596, fact1597, fact1598, fact1599, fact1600,
    fact1601, fact1602, fact1603, fact1604, fact1605, fact1606, fact1607⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises685 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)) =
    (fun i ↦ (134489088 : Nat).testBit i.val) :=
  Core.mk_realises 134489088 (dec_false fact1578) (dec_false fact1579) (dec_false fact1580)
    (dec_false fact1581) (dec_false fact1582) (dec_false fact1583) (dec_false fact1584) (dec_false
    fact1585) (dec_false fact1586) (dec_false fact1587) (dec_true fact1588) (dec_false fact1589)
    (dec_false fact1590) (dec_true fact1591) (dec_false fact1592) (dec_false fact1593) (dec_false
    fact1594) (dec_false fact1595) (dec_true fact1596) (dec_false fact1597) (dec_false fact1598)
    (dec_false fact1599) (dec_false fact1600) (dec_false fact1601) (dec_false fact1602) (dec_false
    fact1603) (dec_false fact1604) (dec_true fact1605) (dec_false fact1606) (dec_false fact1607)

/-- Existence of the indicated topological profile. -/
theorem existsRow685 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489088 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)), inferInstance, realises685⟩
-- 100000000010010000100000000100: wedge(kirch-space, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness686 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) := ⟨fact1608, fact1609,
    fact1610, fact1611, fact1612, fact1613, fact1614, fact1615, fact1616, fact1617, fact1618,
    fact1619, fact1620, fact1621, fact1622, fact1623, fact1625, fact1624, fact1626, fact1627,
    fact1628, fact1629, fact1630, fact1631, fact1632, fact1633, fact1634, fact1635, fact1636,
    fact1637⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises686 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KirchSpace) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) = (fun i ↦ (134489089 : Nat).testBit i.val) :=
  Core.mk_realises 134489089 (dec_true fact1608) (dec_false fact1609) (dec_false fact1610)
    (dec_false fact1611) (dec_false fact1612) (dec_false fact1613) (dec_false fact1614) (dec_false
    fact1615) (dec_false fact1616) (dec_false fact1617) (dec_true fact1618) (dec_false fact1619)
    (dec_false fact1620) (dec_true fact1621) (dec_false fact1622) (dec_false fact1623) (dec_false
    fact1625) (dec_false fact1624) (dec_true fact1626) (dec_false fact1627) (dec_false fact1628)
    (dec_false fact1629) (dec_false fact1630) (dec_false fact1631) (dec_false fact1632) (dec_false
    fact1633) (dec_false fact1634) (dec_true fact1635) (dec_false fact1636) (dec_false fact1637)

/-- Existence of the indicated topological profile. -/
theorem existsRow686 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489089 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KirchSpace)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))), inferInstance, realises686⟩
-- 111100000010010000100000000100: wedge(hewitt-bernstein-tpd, k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness689 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact1638, fact1639, fact1640,
    fact1641, fact1642, fact1643, fact1644, fact1645, fact1646, fact1647, fact1648, fact1649,
    fact1650, fact1651, fact1652, fact1653, fact1654, fact1655, fact1656, fact1657, fact1658,
    fact1659, fact1660, fact1661, fact1662, fact1663, fact1664, fact1665, fact1666, fact1667⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises689 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) = (fun i ↦ (134489103 : Nat).testBit i.val)
    :=
  Core.mk_realises 134489103 (dec_true fact1638) (dec_true fact1639) (dec_true fact1640) (dec_true
    fact1641) (dec_false fact1642) (dec_false fact1643) (dec_false fact1644) (dec_false fact1645)
    (dec_false fact1646) (dec_false fact1647) (dec_true fact1648) (dec_false fact1649) (dec_false
    fact1650) (dec_true fact1651) (dec_false fact1652) (dec_false fact1653) (dec_false fact1654)
    (dec_false fact1655) (dec_true fact1656) (dec_false fact1657) (dec_false fact1658) (dec_false
    fact1659) (dec_false fact1660) (dec_false fact1661) (dec_false fact1662) (dec_false fact1663)
    (dec_false fact1664) (dec_true fact1665) (dec_false fact1666) (dec_false fact1667)

/-- Existence of the indicated topological profile. -/
theorem existsRow689 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134489103 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittBernsteinTPD.Space)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises689⟩
-- 111100000011110000100000000100: wedge( hewitt-condensed-bernstein-cone,
--   k-modified-hewitt-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness704 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)))) := ⟨fact1668, fact1669, fact1670,
    fact1671, fact1672, fact1673, fact1674, fact1675, fact1676, fact1677, fact1678, fact1679,
    fact1680, fact1681, fact1682, fact1683, fact1684, fact1685, fact1686, fact1687, fact1688,
    fact1689, fact1690, fact1691, fact1692, fact1693, fact1694, fact1695, fact1696, fact1697⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises704 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)) = (fun i ↦ (134495247 : Nat).testBit i.val)
    :=
  Core.mk_realises 134495247 (dec_true fact1668) (dec_true fact1669) (dec_true fact1670) (dec_true
    fact1671) (dec_false fact1672) (dec_false fact1673) (dec_false fact1674) (dec_false fact1675)
    (dec_false fact1676) (dec_false fact1677) (dec_true fact1678) (dec_true fact1679) (dec_true
    fact1680) (dec_true fact1681) (dec_false fact1682) (dec_false fact1683) (dec_false fact1684)
    (dec_false fact1685) (dec_true fact1686) (dec_false fact1687) (dec_false fact1688) (dec_false
    fact1689) (dec_false fact1690) (dec_false fact1691) (dec_false fact1692) (dec_false fact1693)
    (dec_false fact1694) (dec_true fact1695) (dec_false fact1696) (dec_false fact1697)

/-- Existence of the indicated topological profile. -/
theorem existsRow704 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134495247 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.HewittCondensedBernsteinCone)
    (TopologyByExample.KModifiedHewittCorkscrew.Space)), inferInstance, realises704⟩
-- 111100000011111100100000000100: k-modified-hewitt-corkscrew

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness734 : (T0Space TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (T1Space
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (T2Space
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (T25Space
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(RegularSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(NormalSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (PreconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (LocallyConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (LocallyPathConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KModifiedHewittCorkscrew.Space)
    ∧ (¬(CompactSpace TopologyByExample.KModifiedHewittCorkscrew.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.KModifiedHewittCorkscrew.Space)) := ⟨Shared03.fact1216, Shared03.fact1200,
    Shared03.fact1199, Shared03.fact1198, fact207, fact203, fact210, fact213, fact215, fact217,
    Shared03.fact1204, Shared03.fact1206, Shared03.fact1207, Shared03.fact1212, Shared03.fact1205,
    fact238, fact1698, fact1699, Shared03.fact1203, fact230, fact232, fact234, fact236, fact239,
    fact205, fact204, fact243, fact1451, fact247, fact249⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises734 : Core.studyRow (TopologyByExample.KModifiedHewittCorkscrew.Space) = (fun i ↦
    (134544399 : Nat).testBit i.val) :=
  Core.mk_realises 134544399 (dec_true Shared03.fact1216) (dec_true Shared03.fact1200) (dec_true
    Shared03.fact1199) (dec_true Shared03.fact1198) (dec_false fact207) (dec_false fact203)
    (dec_false fact210) (dec_false fact213) (dec_false fact215) (dec_false fact217) (dec_true
    Shared03.fact1204) (dec_true Shared03.fact1206) (dec_true Shared03.fact1207) (dec_true
    Shared03.fact1212) (dec_true Shared03.fact1205) (dec_true fact238) (dec_false fact1698)
    (dec_false fact1699) (dec_true Shared03.fact1203) (dec_false fact230) (dec_false fact232)
    (dec_false fact234) (dec_false fact236) (dec_false fact239) (dec_false fact205) (dec_false
    fact204) (dec_false fact243) (dec_true fact1451) (dec_false fact247) (dec_false fact249)

/-- Existence of the indicated topological profile. -/
theorem existsRow734 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134544399 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KModifiedHewittCorkscrew.Space), inferInstance, realises734⟩
-- 111110000000000000010000000100: wedge(irregular-lattice, pathless-cone(irregular-lattice))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness746 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))) := ⟨fact1700,
    fact1701, fact1702, fact1703, fact1704, fact1705, fact1706, fact1707, fact1708, fact1709,
    fact1710, fact1711, fact1712, fact1713, fact1714, fact1715, fact1716, fact1717, fact1718,
    fact1719, fact1720, fact1721, fact1722, fact1723, fact1724, fact1725, fact1726, fact1727,
    fact1728, fact1729⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises746 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IrregularLattice) (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) = (fun i ↦ (134742047 : Nat).testBit i.val) :=
  Core.mk_realises 134742047 (dec_true fact1700) (dec_true fact1701) (dec_true fact1702) (dec_true
    fact1703) (dec_true fact1704) (dec_false fact1705) (dec_false fact1706) (dec_false fact1707)
    (dec_false fact1708) (dec_false fact1709) (dec_false fact1710) (dec_false fact1711) (dec_false
    fact1712) (dec_false fact1713) (dec_false fact1714) (dec_false fact1715) (dec_false fact1716)
    (dec_false fact1717) (dec_false fact1718) (dec_true fact1719) (dec_false fact1720) (dec_false
    fact1721) (dec_false fact1722) (dec_false fact1723) (dec_false fact1724) (dec_false fact1725)
    (dec_false fact1726) (dec_true fact1727) (dec_false fact1728) (dec_false fact1729)

/-- Existence of the indicated topological profile. -/
theorem existsRow746 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134742047 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IrregularLattice)
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))), inferInstance,
    realises746⟩
-- 111111111100000000010000000100: sum(knaster-bing-h-bouquet, knaster-bing-h-bouquet)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness752 : (T0Space ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (T1Space ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (T2Space ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (T25Space ((TopologyByExample.KnasterBingHBouquet)
    ⊕ (TopologyByExample.KnasterBingHBouquet))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet))) ∧
    (RegularSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet))) ∧
    (NormalSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet))) ∧ (¬(CompactSpace
    ((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)))) := ⟨fact1730, fact1731, fact1732, fact1733,
    fact1734, fact1735, fact1736, fact1737, fact1738, fact1739, fact1741, fact1742, fact1743,
    fact1744, fact1745, fact1746, fact1747, fact1748, fact1749, fact1750, fact1751, fact1752,
    fact1753, fact1754, fact1755, fact1756, fact1757, fact1758, fact1759, fact1760⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises752 : Core.studyRow ((TopologyByExample.KnasterBingHBouquet) ⊕
    (TopologyByExample.KnasterBingHBouquet)) = (fun i ↦ (134743039 : Nat).testBit i.val) :=
  Core.mk_realises 134743039 (dec_true fact1730) (dec_true fact1731) (dec_true fact1732) (dec_true
    fact1733) (dec_true fact1734) (dec_true fact1735) (dec_true fact1736) (dec_true fact1737)
    (dec_true fact1738) (dec_true fact1739) (dec_false fact1741) (dec_false fact1742) (dec_false
    fact1743) (dec_false fact1744) (dec_false fact1745) (dec_false fact1746) (dec_false fact1747)
    (dec_false fact1748) (dec_false fact1749) (dec_true fact1750) (dec_false fact1751) (dec_false
    fact1752) (dec_false fact1753) (dec_false fact1754) (dec_false fact1755) (dec_false fact1756)
    (dec_false fact1757) (dec_true fact1758) (dec_false fact1759) (dec_false fact1760)

/-- Existence of the indicated topological profile. -/
theorem existsRow752 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743039 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KnasterBingHBouquet) ⊕ (TopologyByExample.KnasterBingHBouquet)),
    inferInstance, realises752⟩
-- 111110000010000000010000000100: pathless-cone(irregular-lattice)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness756 : (T0Space (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) ∧ (T1Space (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) ∧ (T2Space (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) ∧ (T25Space (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))) ∧ (¬(RegularSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(NormalSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))))
    ∧ (PreconnectedSpace (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(DiscreteTopology (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice))) ∧ (¬(CompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)))) := ⟨fact334, fact336,
    fact338, fact340, fact342, fact344, fact346, fact348, fact350, fact352, fact375, fact359,
    fact361, fact363, fact365, fact367, fact357, fact1761, fact372, fact355, fact378, fact380,
    fact382, fact384, fact377, fact387, fact389, fact864, fact392, fact394⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises756 : Core.studyRow (TopologyByExample.PathlessCone
    (TopologyByExample.IrregularLattice)) = (fun i ↦ (134743071 : Nat).testBit i.val) :=
  Core.mk_realises 134743071 (dec_true fact334) (dec_true fact336) (dec_true fact338) (dec_true
    fact340) (dec_true fact342) (dec_false fact344) (dec_false fact346) (dec_false fact348)
    (dec_false fact350) (dec_false fact352) (dec_true fact375) (dec_false fact359) (dec_false
    fact361) (dec_false fact363) (dec_false fact365) (dec_false fact367) (dec_false fact357)
    (dec_false fact1761) (dec_false fact372) (dec_true fact355) (dec_false fact378) (dec_false
    fact380) (dec_false fact382) (dec_false fact384) (dec_false fact377) (dec_false fact387)
    (dec_false fact389) (dec_true fact864) (dec_false fact392) (dec_false fact394)

/-- Existence of the indicated topological profile. -/
theorem existsRow756 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134743071 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (TopologyByExample.IrregularLattice)), inferInstance,
    realises756⟩
-- 111000000000010000010000000100: sum(kirch-space, kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness764 : (T0Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))) ∧
    (T1Space ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))) ∧ (T2Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))) ∧ (¬(T25Space
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(NormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace ((TopologyByExample.KirchSpace)
    ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))))
    ∧ (¬(TotallySeparatedSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))))
    ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace))) ∧ (¬(CompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)))) := ⟨fact1762, fact1763,
    fact1764, fact1765, fact1766, fact1767, fact1768, fact1769, fact1770, fact1771, fact1772,
    fact1773, fact1774, fact1775, fact1776, fact1777, fact1778, fact1779, fact1780, fact1781,
    fact1782, fact1783, fact1784, fact1785, fact1786, fact1787, fact1788, fact1789, fact1790,
    fact1791⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises764 : Core.studyRow ((TopologyByExample.KirchSpace) ⊕
    (TopologyByExample.KirchSpace)) = (fun i ↦ (134750215 : Nat).testBit i.val) :=
  Core.mk_realises 134750215 (dec_true fact1762) (dec_true fact1763) (dec_true fact1764) (dec_false
    fact1765) (dec_false fact1766) (dec_false fact1767) (dec_false fact1768) (dec_false fact1769)
    (dec_false fact1770) (dec_false fact1771) (dec_false fact1772) (dec_false fact1773) (dec_false
    fact1774) (dec_true fact1775) (dec_false fact1776) (dec_false fact1777) (dec_false fact1778)
    (dec_false fact1779) (dec_false fact1780) (dec_true fact1781) (dec_false fact1782) (dec_false
    fact1783) (dec_false fact1784) (dec_false fact1785) (dec_false fact1786) (dec_false fact1787)
    (dec_false fact1788) (dec_true fact1789) (dec_false fact1790) (dec_false fact1791)

/-- Existence of the indicated topological profile. -/
theorem existsRow764 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750215 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KirchSpace) ⊕ (TopologyByExample.KirchSpace)), inferInstance, realises764⟩
-- 111100000000010000010000000100: sum(finite-discrete, k-modified-hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness765 : (T0Space ((Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (T1Space ((Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T2Space ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T25Space ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace ((Bool)
    ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    ((Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) := ⟨fact1792, fact1793, fact1794,
    fact1795, fact1796, fact1797, fact1798, fact1799, fact1800, fact1801, fact1803, fact1804,
    fact1805, fact1806, fact1807, fact1808, fact1809, fact1810, fact1811, fact1812, fact1813,
    fact1814, fact1815, fact1816, fact1817, fact1818, fact1819, fact1820, fact1821, fact1822⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises765 : Core.studyRow ((Bool) ⊕
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) = (fun i ↦ (134750223 : Nat).testBit
    i.val) :=
  Core.mk_realises 134750223 (dec_true fact1792) (dec_true fact1793) (dec_true fact1794) (dec_true
    fact1795) (dec_false fact1796) (dec_false fact1797) (dec_false fact1798) (dec_false fact1799)
    (dec_false fact1800) (dec_false fact1801) (dec_false fact1803) (dec_false fact1804) (dec_false
    fact1805) (dec_true fact1806) (dec_false fact1807) (dec_false fact1808) (dec_false fact1809)
    (dec_false fact1810) (dec_false fact1811) (dec_true fact1812) (dec_false fact1813) (dec_false
    fact1814) (dec_false fact1815) (dec_false fact1816) (dec_false fact1817) (dec_false fact1818)
    (dec_false fact1819) (dec_true fact1820) (dec_false fact1821) (dec_false fact1822)

/-- Existence of the indicated topological profile. -/
theorem existsRow765 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750223 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.KModifiedHewittBernsteinTPD.Space)), inferInstance, realises765⟩
-- 111110000000010000010000000100: sum(finite-discrete, irregular-lattice-bernstein-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness766 : (T0Space ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧
    (T1Space ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (T2Space ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (T25Space ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(RegularSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(CompletelyRegularSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(NormalSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(CompletelyNormalSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(PerfectlyNormalSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(PreconnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (LocallyConnectedSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(LocallyPathConnectedSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(TotallyDisconnectedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TotallySeparatedSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(ZeroDimensionalSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(DiscreteTopology ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace))) ∧ (¬(CompactSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) ∧ (¬(ParacompactSpace ((Bool) ⊕
    (TopologyByExample.IrregularLatticeBernsteinSpace)))) := ⟨fact1823, fact1824, fact1825,
    fact1826, fact1827, fact1828, fact1829, fact1830, fact1831, fact1832, fact1833, fact1834,
    fact1835, fact1836, fact1837, fact1838, fact1839, fact1840, fact1841, fact1842, fact1843,
    fact1844, fact1845, fact1846, fact1847, fact1848, fact1849, fact1850, fact1851, fact1852⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises766 : Core.studyRow ((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace))
    = (fun i ↦ (134750239 : Nat).testBit i.val) :=
  Core.mk_realises 134750239 (dec_true fact1823) (dec_true fact1824) (dec_true fact1825) (dec_true
    fact1826) (dec_true fact1827) (dec_false fact1828) (dec_false fact1829) (dec_false fact1830)
    (dec_false fact1831) (dec_false fact1832) (dec_false fact1833) (dec_false fact1834) (dec_false
    fact1835) (dec_true fact1836) (dec_false fact1837) (dec_false fact1838) (dec_false fact1839)
    (dec_false fact1840) (dec_false fact1841) (dec_true fact1842) (dec_false fact1843) (dec_false
    fact1844) (dec_false fact1845) (dec_false fact1846) (dec_false fact1847) (dec_false fact1848)
    (dec_false fact1849) (dec_true fact1850) (dec_false fact1851) (dec_false fact1852)

/-- Existence of the indicated topological profile. -/
theorem existsRow766 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134750239 : Nat).testBit i.val) :=
  ⟨((Bool) ⊕ (TopologyByExample.IrregularLatticeBernsteinSpace)), inferInstance, realises766⟩
-- 111100000010010000010000000100: wedge(bernstein-connected-set, k-modified-hewitt-bernstein-tpd)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness775 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)))) := ⟨fact1853, fact1854, fact1855,
    fact1856, fact1857, fact1858, fact1859, fact1860, fact1861, fact1862, fact1863, fact1864,
    fact1865, fact1866, fact1867, fact1868, fact1869, fact1870, fact1871, fact1872, fact1873,
    fact1874, fact1875, fact1876, fact1877, fact1878, fact1879, fact1880, fact1881, fact1882⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises775 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)) = (fun i ↦ (134751247 : Nat).testBit
    i.val) :=
  Core.mk_realises 134751247 (dec_true fact1853) (dec_true fact1854) (dec_true fact1855) (dec_true
    fact1856) (dec_false fact1857) (dec_false fact1858) (dec_false fact1859) (dec_false fact1860)
    (dec_false fact1861) (dec_false fact1862) (dec_true fact1863) (dec_false fact1864) (dec_false
    fact1865) (dec_true fact1866) (dec_false fact1867) (dec_false fact1868) (dec_false fact1869)
    (dec_false fact1870) (dec_false fact1871) (dec_true fact1872) (dec_false fact1873) (dec_false
    fact1874) (dec_false fact1875) (dec_false fact1876) (dec_false fact1877) (dec_false fact1878)
    (dec_false fact1879) (dec_true fact1880) (dec_false fact1881) (dec_false fact1882)

/-- Existence of the indicated topological profile. -/
theorem existsRow775 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751247 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.KModifiedHewittBernsteinTPD.Space)), inferInstance, realises775⟩
-- 111110000010010000010000000100: irregular-lattice-bernstein-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness776 : (T0Space TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (T1Space
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (T2Space
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (T25Space
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.IrregularLatticeBernsteinSpace)
    ∧ (¬(RegularSpace TopologyByExample.IrregularLatticeBernsteinSpace)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(NormalSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (PreconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (LocallyConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.IrregularLatticeBernsteinSpace))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.IrregularLatticeBernsteinSpace)
    ∧ (¬(CompactSpace TopologyByExample.IrregularLatticeBernsteinSpace)) ∧ (¬(ParacompactSpace
    TopologyByExample.IrregularLatticeBernsteinSpace)) := ⟨fact458, fact457, fact463, fact462,
    fact461, fact467, fact469, fact472, fact474, fact476, fact494, fact561, fact563, fact482,
    fact486, fact488, fact1883, fact568, fact571, fact456, fact495, fact497, fact499, fact501,
    fact485, fact484, fact505, fact1418, fact509, fact511⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises776 : Core.studyRow (TopologyByExample.IrregularLatticeBernsteinSpace) = (fun i ↦
    (134751263 : Nat).testBit i.val) :=
  Core.mk_realises 134751263 (dec_true fact458) (dec_true fact457) (dec_true fact463) (dec_true
    fact462) (dec_true fact461) (dec_false fact467) (dec_false fact469) (dec_false fact472)
    (dec_false fact474) (dec_false fact476) (dec_true fact494) (dec_false fact561) (dec_false
    fact563) (dec_true fact482) (dec_false fact486) (dec_false fact488) (dec_false fact1883)
    (dec_false fact568) (dec_false fact571) (dec_true fact456) (dec_false fact495) (dec_false
    fact497) (dec_false fact499) (dec_false fact501) (dec_false fact485) (dec_false fact484)
    (dec_false fact505) (dec_true fact1418) (dec_false fact509) (dec_false fact511)

/-- Existence of the indicated topological profile. -/
theorem existsRow776 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134751263 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IrregularLatticeBernsteinSpace), inferInstance, realises776⟩
-- 111111111110000011010000000100: knaster-bing-h-bouquet

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness802 : (T0Space TopologyByExample.KnasterBingHBouquet) ∧ (T1Space
    TopologyByExample.KnasterBingHBouquet) ∧ (T2Space TopologyByExample.KnasterBingHBouquet) ∧
    (T25Space TopologyByExample.KnasterBingHBouquet) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KnasterBingHBouquet) ∧
    (RegularSpace TopologyByExample.KnasterBingHBouquet) ∧ (CompletelyRegularSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (NormalSpace TopologyByExample.KnasterBingHBouquet) ∧
    (CompletelyNormalSpace TopologyByExample.KnasterBingHBouquet) ∧ (PerfectlyNormalSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (PreconnectedSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (TopologyByExample.HasDispersionPoint
    TopologyByExample.KnasterBingHBouquet) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(DiscreteTopology
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KnasterBingHBouquet) ∧ (¬(CompactSpace
    TopologyByExample.KnasterBingHBouquet)) ∧ (¬(ParacompactSpace
    TopologyByExample.KnasterBingHBouquet)) := ⟨Shared02.fact575, Shared02.fact574,
    Shared02.fact573, Shared02.fact591, Shared02.fact576, Shared02.fact587, Shared02.fact569,
    Shared02.fact567, Shared02.fact566, Shared02.fact565, Shared02.fact570, Shared02.fact586,
    Shared02.fact562, Shared02.fact583, Shared02.fact582, Shared02.fact580, Shared02.fact557,
    Shared02.fact556, Shared02.fact585, Shared02.fact581, Shared02.fact588, Shared02.fact590,
    Shared02.fact592, Shared02.fact589, Shared02.fact560, Shared02.fact559, Shared02.fact564,
    Shared02.fact572, Shared02.fact563, Shared02.fact558⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises802 : Core.studyRow (TopologyByExample.KnasterBingHBouquet) = (fun i ↦ (134940671
    : Nat).testBit i.val) :=
  Core.mk_realises 134940671 (dec_true Shared02.fact575) (dec_true Shared02.fact574) (dec_true
    Shared02.fact573) (dec_true Shared02.fact591) (dec_true Shared02.fact576) (dec_true
    Shared02.fact587) (dec_true Shared02.fact569) (dec_true Shared02.fact567) (dec_true
    Shared02.fact566) (dec_true Shared02.fact565) (dec_true Shared02.fact570) (dec_false
    Shared02.fact586) (dec_false Shared02.fact562) (dec_false Shared02.fact583) (dec_false
    Shared02.fact582) (dec_false Shared02.fact580) (dec_true Shared02.fact557) (dec_true
    Shared02.fact556) (dec_false Shared02.fact585) (dec_true Shared02.fact581) (dec_false
    Shared02.fact588) (dec_false Shared02.fact590) (dec_false Shared02.fact592) (dec_false
    Shared02.fact589) (dec_false Shared02.fact560) (dec_false Shared02.fact559) (dec_false
    Shared02.fact564) (dec_true Shared02.fact572) (dec_false Shared02.fact563) (dec_false
    Shared02.fact558)

/-- Existence of the indicated topological profile. -/
theorem existsRow802 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134940671 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KnasterBingHBouquet), inferInstance, realises802⟩
-- 111000000010010000110000000100: kirch-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness808 : (T0Space TopologyByExample.KirchSpace) ∧ (T1Space
    TopologyByExample.KirchSpace) ∧ (T2Space TopologyByExample.KirchSpace) ∧ (¬(T25Space
    TopologyByExample.KirchSpace)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KirchSpace)) ∧ (¬(RegularSpace TopologyByExample.KirchSpace)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.KirchSpace)) ∧ (¬(NormalSpace
    TopologyByExample.KirchSpace)) ∧ (¬(CompletelyNormalSpace TopologyByExample.KirchSpace)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.KirchSpace)) ∧ (PreconnectedSpace
    TopologyByExample.KirchSpace) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KirchSpace)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KirchSpace)) ∧ (LocallyConnectedSpace TopologyByExample.KirchSpace) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.KirchSpace)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.KirchSpace)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.KirchSpace)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.KirchSpace)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.KirchSpace) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KirchSpace) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.KirchSpace)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KirchSpace)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.KirchSpace)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.KirchSpace)) ∧ (¬(DiscreteTopology
    TopologyByExample.KirchSpace)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KirchSpace)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KirchSpace)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KirchSpace) ∧ (¬(CompactSpace TopologyByExample.KirchSpace)) ∧
    (¬(ParacompactSpace TopologyByExample.KirchSpace)) := ⟨Shared02.fact839, Shared02.fact799,
    Shared02.fact798, Shared01.fact483, Shared01.fact484, Shared02.fact807, Shared02.fact808,
    Shared02.fact809, Shared02.fact810, Shared01.fact492, Shared02.fact820, Shared01.fact491,
    Shared01.fact462, Shared02.fact826, Shared02.fact828, Shared02.fact824, Shared01.fact465,
    Shared01.fact486, Shared01.fact494, Shared02.fact800, Shared01.fact496, Shared01.fact497,
    Shared01.fact498, Shared02.fact836, Shared02.fact823, Shared01.fact472, Shared01.fact473,
    Shared01.fact481, Shared01.fact471, Shared01.fact490⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises808 : Core.studyRow (TopologyByExample.KirchSpace) = (fun i ↦ (135013383 :
    Nat).testBit i.val) :=
  Core.mk_realises 135013383 (dec_true Shared02.fact839) (dec_true Shared02.fact799) (dec_true
    Shared02.fact798) (dec_false Shared01.fact483) (dec_false Shared01.fact484) (dec_false
    Shared02.fact807) (dec_false Shared02.fact808) (dec_false Shared02.fact809) (dec_false
    Shared02.fact810) (dec_false Shared01.fact492) (dec_true Shared02.fact820) (dec_false
    Shared01.fact491) (dec_false Shared01.fact462) (dec_true Shared02.fact826) (dec_false
    Shared02.fact828) (dec_false Shared02.fact824) (dec_false Shared01.fact465) (dec_false
    Shared01.fact486) (dec_true Shared01.fact494) (dec_true Shared02.fact800) (dec_false
    Shared01.fact496) (dec_false Shared01.fact497) (dec_false Shared01.fact498) (dec_false
    Shared02.fact836) (dec_false Shared02.fact823) (dec_false Shared01.fact472) (dec_false
    Shared01.fact473) (dec_true Shared01.fact481) (dec_false Shared01.fact471) (dec_false
    Shared01.fact490)

/-- Existence of the indicated topological profile. -/
theorem existsRow808 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135013383 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KirchSpace), inferInstance, realises808⟩
-- 111100000010010000110000000100: k-modified-hewitt-bernstein-tpd

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness809 : (T0Space TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (T1Space
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (T2Space
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (T25Space
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(RegularSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(NormalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (PreconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧
    (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (LocallyConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.KModifiedHewittBernsteinTPD.Space)
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(DiscreteTopology
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧
    (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space) ∧ (¬(CompactSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.KModifiedHewittBernsteinTPD.Space)) := ⟨fact398, fact397, fact402, fact401,
    fact410, fact406, fact413, fact416, fact418, fact420, fact437, fact525, fact527, fact427,
    fact429, fact431, fact1884, fact532, fact405, fact396, fact438, fact440, fact442, fact444,
    fact408, fact407, fact448, fact1386, fact452, fact454⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises809 : Core.studyRow (TopologyByExample.KModifiedHewittBernsteinTPD.Space) = (fun i
    ↦ (135013391 : Nat).testBit i.val) :=
  Core.mk_realises 135013391 (dec_true fact398) (dec_true fact397) (dec_true fact402) (dec_true
    fact401) (dec_false fact410) (dec_false fact406) (dec_false fact413) (dec_false fact416)
    (dec_false fact418) (dec_false fact420) (dec_true fact437) (dec_false fact525) (dec_false
    fact527) (dec_true fact427) (dec_false fact429) (dec_false fact431) (dec_false fact1884)
    (dec_false fact532) (dec_true fact405) (dec_true fact396) (dec_false fact438) (dec_false
    fact440) (dec_false fact442) (dec_false fact444) (dec_false fact408) (dec_false fact407)
    (dec_false fact448) (dec_true fact1386) (dec_false fact452) (dec_false fact454)

/-- Existence of the indicated topological profile. -/
theorem existsRow809 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (135013391 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KModifiedHewittBernsteinTPD.Space), inferInstance, realises809⟩
-- 111110000000000000011100000100: sum(irregular-lattice, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness830 : (T0Space ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.IrregularLattice)
    ⊕ (ℚ))) ∧ (T25Space ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧
    (¬(RegularSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(NormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧
    (TotallyDisconnectedSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧
    (TotallySeparatedSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ))) ∧
    (¬(CompactSpace ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (ℚ)))) := ⟨fact1885, fact1886, fact1887, fact1888,
    fact1889, fact1890, fact1891, fact1892, fact1893, fact1894, fact1896, fact1897, fact1898,
    fact1899, fact1900, fact1901, fact1902, fact1903, fact1904, fact1905, fact1906, fact1907,
    fact1908, fact1909, fact1910, fact1911, fact1912, fact1913, fact1914, fact1915⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises830 : Core.studyRow ((TopologyByExample.IrregularLattice) ⊕ (ℚ)) = (fun i ↦
    (137887775 : Nat).testBit i.val) :=
  Core.mk_realises 137887775 (dec_true fact1885) (dec_true fact1886) (dec_true fact1887) (dec_true
    fact1888) (dec_true fact1889) (dec_false fact1890) (dec_false fact1891) (dec_false fact1892)
    (dec_false fact1893) (dec_false fact1894) (dec_false fact1896) (dec_false fact1897) (dec_false
    fact1898) (dec_false fact1899) (dec_false fact1900) (dec_false fact1901) (dec_false fact1902)
    (dec_false fact1903) (dec_false fact1904) (dec_true fact1905) (dec_true fact1906) (dec_true
    fact1907) (dec_false fact1908) (dec_false fact1909) (dec_false fact1910) (dec_false fact1911)
    (dec_false fact1912) (dec_true fact1913) (dec_false fact1914) (dec_false fact1915)

/-- Existence of the indicated topological profile. -/
theorem existsRow830 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (137887775 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLattice) ⊕ (ℚ)), inferInstance, realises830⟩
-- 111110000000000000011101000100: irregular-lattice

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness874 : (T0Space TopologyByExample.IrregularLattice) ∧ (T1Space
    TopologyByExample.IrregularLattice) ∧ (T2Space TopologyByExample.IrregularLattice) ∧ (T25Space
    TopologyByExample.IrregularLattice) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.IrregularLattice) ∧ (¬(RegularSpace TopologyByExample.IrregularLattice)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.IrregularLattice)) ∧ (¬(NormalSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(PreconnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.IrregularLattice)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.IrregularLattice)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.IrregularLattice) ∧ (TotallyDisconnectedSpace
    TopologyByExample.IrregularLattice) ∧ (TotallySeparatedSpace
    TopologyByExample.IrregularLattice) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.IrregularLattice)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.IrregularLattice) ∧ (¬(DiscreteTopology TopologyByExample.IrregularLattice))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.IrregularLattice)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.IrregularLattice)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.IrregularLattice) ∧
    (¬(CompactSpace TopologyByExample.IrregularLattice)) ∧ (¬(ParacompactSpace
    TopologyByExample.IrregularLattice)) := ⟨Shared03.fact512, Shared03.fact513, Shared03.fact490,
    Shared03.fact514, Shared03.fact506, Shared03.fact486, Shared03.fact495, Shared03.fact497,
    Shared03.fact498, Shared03.fact511, fact764, fact766, fact768, Shared03.fact508,
    Shared03.fact510, Shared03.fact507, fact1916, fact1917, fact763, Shared03.fact509,
    Shared03.fact494, Shared03.fact489, Shared03.fact496, Shared03.fact492, Shared03.fact505,
    Shared03.fact487, Shared03.fact488, Shared03.fact501, Shared03.fact484, Shared03.fact503⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises874 : Core.studyRow (TopologyByExample.IrregularLattice) = (fun i ↦ (146276383 :
    Nat).testBit i.val) :=
  Core.mk_realises 146276383 (dec_true Shared03.fact512) (dec_true Shared03.fact513) (dec_true
    Shared03.fact490) (dec_true Shared03.fact514) (dec_true Shared03.fact506) (dec_false
    Shared03.fact486) (dec_false Shared03.fact495) (dec_false Shared03.fact497) (dec_false
    Shared03.fact498) (dec_false Shared03.fact511) (dec_false fact764) (dec_false fact766)
    (dec_false fact768) (dec_false Shared03.fact508) (dec_false Shared03.fact510) (dec_false
    Shared03.fact507) (dec_false fact1916) (dec_false fact1917) (dec_false fact763) (dec_true
    Shared03.fact509) (dec_true Shared03.fact494) (dec_true Shared03.fact489) (dec_false
    Shared03.fact496) (dec_true Shared03.fact492) (dec_false Shared03.fact505) (dec_false
    Shared03.fact487) (dec_false Shared03.fact488) (dec_true Shared03.fact501) (dec_false
    Shared03.fact484) (dec_false Shared03.fact503)

/-- Existence of the indicated topological profile. -/
theorem existsRow874 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (146276383 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IrregularLattice), inferInstance, realises874⟩
-- 100000000011100000000000000101: uniform-cone(khalimsky-sequence-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness919 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval))) ∧
    (¬(CompactSpace (TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval))))
    ∧ (ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval))) := ⟨fact1920, fact1927, fact1931, fact1933,
    fact1935, fact1937, fact1939, fact1940, fact1942, fact1944, fact1946, fact1945, fact1947,
    fact1948, fact1950, fact1951, fact1953, fact1954, fact1955, fact1956, fact1957, fact1958,
    fact1959, fact1960, fact1963, fact1962, fact1965, fact1968, fact1970, fact1971⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises919 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskySequenceInterval)) = (fun i ↦ (671095809 : Nat).testBit i.val) :=
  Core.mk_realises 671095809 (dec_true fact1920) (dec_false fact1927) (dec_false fact1931)
    (dec_false fact1933) (dec_false fact1935) (dec_false fact1937) (dec_false fact1939) (dec_false
    fact1940) (dec_false fact1942) (dec_false fact1944) (dec_true fact1946) (dec_true fact1945)
    (dec_true fact1947) (dec_false fact1948) (dec_false fact1950) (dec_false fact1951) (dec_false
    fact1953) (dec_false fact1954) (dec_false fact1955) (dec_false fact1956) (dec_false fact1957)
    (dec_false fact1958) (dec_false fact1959) (dec_false fact1960) (dec_false fact1963) (dec_false
    fact1962) (dec_false fact1965) (dec_true fact1968) (dec_false fact1970) (dec_true fact1971)

/-- Existence of the indicated topological profile. -/
theorem existsRow919 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671095809 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KhalimskySequenceInterval)), inferInstance,
    realises919⟩
-- 100000000000010000000000000101: sum(khalimsky-line, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness932 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(RegularSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay))))
    ∧ (¬(CompletelyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(CompactSpace ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) := ⟨fact1972, fact1973, fact1974, fact1975,
    fact1976, fact1977, fact1978, fact1979, fact1980, fact1981, fact1983, fact1984, fact1985,
    fact1986, fact1987, fact1988, fact1989, fact1990, fact1991, fact1992, fact1993, fact1994,
    fact1995, fact1996, fact1997, fact1998, fact1999, fact2000, fact2001, fact2002⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises932 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)) = (fun i ↦ (671096833 : Nat).testBit i.val) :=
  Core.mk_realises 671096833 (dec_true fact1972) (dec_false fact1973) (dec_false fact1974)
    (dec_false fact1975) (dec_false fact1976) (dec_false fact1977) (dec_false fact1978) (dec_false
    fact1979) (dec_false fact1980) (dec_false fact1981) (dec_false fact1983) (dec_false fact1984)
    (dec_false fact1985) (dec_true fact1986) (dec_false fact1987) (dec_false fact1988) (dec_false
    fact1989) (dec_false fact1990) (dec_false fact1991) (dec_false fact1992) (dec_false fact1993)
    (dec_false fact1994) (dec_false fact1995) (dec_false fact1996) (dec_false fact1997) (dec_false
    fact1998) (dec_false fact1999) (dec_true fact2000) (dec_false fact2001) (dec_true fact2002)

/-- Existence of the indicated topological profile. -/
theorem existsRow932 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096833 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (OnePoint TopologyByExample.OpenLongRay)), inferInstance,
    realises932⟩
-- 100000000011010000000000000101: wedge(khalimsky-line, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness958 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))) := ⟨fact2003,
    fact2004, fact2005, fact2006, fact2007, fact2008, fact2009, fact2010, fact2011, fact2012,
    fact2013, fact2014, fact2015, fact2016, fact2017, fact2018, fact2020, fact2021, fact2022,
    fact2023, fact2024, fact2025, fact2026, fact2027, fact2028, fact2029, fact2030, fact2031,
    fact2032, fact2033⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises958 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)) = (fun i ↦
    (671099905 : Nat).testBit i.val) :=
  Core.mk_realises 671099905 (dec_true fact2003) (dec_false fact2004) (dec_false fact2005)
    (dec_false fact2006) (dec_false fact2007) (dec_false fact2008) (dec_false fact2009) (dec_false
    fact2010) (dec_false fact2011) (dec_false fact2012) (dec_true fact2013) (dec_true fact2014)
    (dec_false fact2015) (dec_true fact2016) (dec_false fact2017) (dec_false fact2018) (dec_false
    fact2020) (dec_false fact2021) (dec_false fact2022) (dec_false fact2023) (dec_false fact2024)
    (dec_false fact2025) (dec_false fact2026) (dec_false fact2027) (dec_false fact2028) (dec_false
    fact2029) (dec_false fact2030) (dec_true fact2031) (dec_false fact2032) (dec_true fact2033)

/-- Existence of the indicated topological profile. -/
theorem existsRow958 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671099905 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)), inferInstance, realises958⟩
-- 100000000011110000000000000101: uniform-cone(wedge(khalimsky-line, long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness968 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2034,
    fact2035, fact2036, fact2037, fact2038, fact2039, fact2040, fact2041, fact2042, fact2043,
    fact2045, fact2044, fact2046, fact2047, fact2048, fact2049, fact2051, fact2052, fact2053,
    fact2054, fact2055, fact2056, fact2057, fact2058, fact2060, fact2059, fact2061, fact2062,
    fact2063, fact2064⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises968 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine) (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (671104001 : Nat).testBit i.val) :=
  Core.mk_realises 671104001 (dec_true fact2034) (dec_false fact2035) (dec_false fact2036)
    (dec_false fact2037) (dec_false fact2038) (dec_false fact2039) (dec_false fact2040) (dec_false
    fact2041) (dec_false fact2042) (dec_false fact2043) (dec_true fact2045) (dec_true fact2044)
    (dec_true fact2046) (dec_true fact2047) (dec_false fact2048) (dec_false fact2049) (dec_false
    fact2051) (dec_false fact2052) (dec_false fact2053) (dec_false fact2054) (dec_false fact2055)
    (dec_false fact2056) (dec_false fact2057) (dec_false fact2058) (dec_false fact2060) (dec_false
    fact2059) (dec_false fact2061) (dec_true fact2062) (dec_false fact2063) (dec_true fact2064)

/-- Existence of the indicated topological profile. -/
theorem existsRow968 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104001 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises968⟩
-- 000000000000011000000000000101: sum(khalimsky-line, indiscrete-loop-blowup(khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness980 : (¬(T0Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) := ⟨fact2066,
    fact2068, fact2074, fact2076, fact2078, fact2079, fact2081, fact2083, fact2085, fact2087,
    fact2089, fact2090, fact2091, fact2093, fact2095, fact2097, fact2098, fact2099, fact2100,
    fact2102, fact2104, fact2106, fact2108, fact2110, fact2112, fact2114, fact2116, fact2118,
    fact2120, fact2122⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises980 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))) = (fun i ↦
    (671113216 : Nat).testBit i.val) :=
  Core.mk_realises 671113216 (dec_false fact2066) (dec_false fact2068) (dec_false fact2074)
    (dec_false fact2076) (dec_false fact2078) (dec_false fact2079) (dec_false fact2081) (dec_false
    fact2083) (dec_false fact2085) (dec_false fact2087) (dec_false fact2089) (dec_false fact2090)
    (dec_false fact2091) (dec_true fact2093) (dec_true fact2095) (dec_false fact2097) (dec_false
    fact2098) (dec_false fact2099) (dec_false fact2100) (dec_false fact2102) (dec_false fact2104)
    (dec_false fact2106) (dec_false fact2108) (dec_false fact2110) (dec_false fact2112) (dec_false
    fact2114) (dec_false fact2116) (dec_true fact2118) (dec_false fact2120) (dec_true fact2122)

/-- Existence of the indicated topological profile. -/
theorem existsRow980 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113216 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))), inferInstance, realises980⟩
-- 100000000000011000000000000101: sum(khalimsky-line, uniform-cone(khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness981 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(DiscreteTopology ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) := ⟨fact2123, fact2124,
    fact2125, fact2126, fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2134,
    fact2135, fact2136, fact2137, fact2139, fact2140, fact2141, fact2142, fact2143, fact2144,
    fact2145, fact2146, fact2147, fact2149, fact2150, fact2151, fact2152, fact2153, fact2154,
    fact2156⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises981 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))) = (fun i ↦ (671113217 :
    Nat).testBit i.val) :=
  Core.mk_realises 671113217 (dec_true fact2123) (dec_false fact2124) (dec_false fact2125)
    (dec_false fact2126) (dec_false fact2127) (dec_false fact2128) (dec_false fact2129) (dec_false
    fact2130) (dec_false fact2131) (dec_false fact2132) (dec_false fact2134) (dec_false fact2135)
    (dec_false fact2136) (dec_true fact2137) (dec_true fact2139) (dec_false fact2140) (dec_false
    fact2141) (dec_false fact2142) (dec_false fact2143) (dec_false fact2144) (dec_false fact2145)
    (dec_false fact2146) (dec_false fact2147) (dec_false fact2149) (dec_false fact2150) (dec_false
    fact2151) (dec_false fact2152) (dec_true fact2153) (dec_false fact2154) (dec_true fact2156)

/-- Existence of the indicated topological profile. -/
theorem existsRow981 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113217 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))), inferInstance, realises981⟩
-- 000000000011011000000000000101: indiscrete-loop-blowup(khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness990 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine))) := ⟨fact2065,
    fact2067, fact2073, fact2075, fact2077, fact2072, fact2080, fact2082, fact2084, fact2086,
    fact2157, fact2158, fact2159, fact2092, fact2094, fact2096, fact2160, fact2161, fact2162,
    fact2101, fact2103, fact2105, fact2107, fact2109, fact2111, fact2113, fact2115, fact2117,
    fact2119, fact2121⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises990 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (671116288 : Nat).testBit i.val) :=
  Core.mk_realises 671116288 (dec_false fact2065) (dec_false fact2067) (dec_false fact2073)
    (dec_false fact2075) (dec_false fact2077) (dec_false fact2072) (dec_false fact2080) (dec_false
    fact2082) (dec_false fact2084) (dec_false fact2086) (dec_true fact2157) (dec_true fact2158)
    (dec_false fact2159) (dec_true fact2092) (dec_true fact2094) (dec_false fact2096) (dec_false
    fact2160) (dec_false fact2161) (dec_false fact2162) (dec_false fact2101) (dec_false fact2103)
    (dec_false fact2105) (dec_false fact2107) (dec_false fact2109) (dec_false fact2111) (dec_false
    fact2113) (dec_false fact2115) (dec_true fact2117) (dec_false fact2119) (dec_true fact2121)

/-- Existence of the indicated topological profile. -/
theorem existsRow990 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116288 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.KhalimskyLine)), inferInstance,
    realises990⟩
-- 100000000011011000000000000101: wedge(khalimsky-line, uniform-cone(khalimsky-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness991 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine)))) := ⟨fact2163, fact2164,
    fact2165, fact2166, fact2167, fact2168, fact2169, fact2170, fact2171, fact2172, fact2173,
    fact2174, fact2175, fact2176, fact2177, fact2178, fact2180, fact2181, fact2179, fact2182,
    fact2183, fact2184, fact2185, fact2186, fact2187, fact2188, fact2189, fact2190, fact2191,
    fact2192⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises991 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyLine))) = (fun i ↦ (671116289 : Nat).testBit i.val) :=
  Core.mk_realises 671116289 (dec_true fact2163) (dec_false fact2164) (dec_false fact2165)
    (dec_false fact2166) (dec_false fact2167) (dec_false fact2168) (dec_false fact2169) (dec_false
    fact2170) (dec_false fact2171) (dec_false fact2172) (dec_true fact2173) (dec_true fact2174)
    (dec_false fact2175) (dec_true fact2176) (dec_true fact2177) (dec_false fact2178) (dec_false
    fact2180) (dec_false fact2181) (dec_false fact2179) (dec_false fact2182) (dec_false fact2183)
    (dec_false fact2184) (dec_false fact2185) (dec_false fact2186) (dec_false fact2187) (dec_false
    fact2188) (dec_false fact2189) (dec_true fact2190) (dec_false fact2191) (dec_true fact2192)

/-- Existence of the indicated topological profile. -/
theorem existsRow991 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671116289 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyLine))), inferInstance, realises991⟩
-- 000000010011111100000000000101: wedge(real-line, open-extension(interlocking-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1029 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval)))) := ⟨fact2193, fact2194, fact2195, fact2196,
    fact2197, fact2198, fact2199, fact2200, fact2201, fact2202, fact2203, fact2204, fact2205,
    fact2206, fact2207, fact2208, fact2209, fact2211, fact2210, fact2212, fact2213, fact2214,
    fact2215, fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1029 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.InterlockingInterval))) = (fun i ↦
    (671153280 : Nat).testBit i.val) :=
  Core.mk_realises 671153280 (dec_false fact2193) (dec_false fact2194) (dec_false fact2195)
    (dec_false fact2196) (dec_false fact2197) (dec_false fact2198) (dec_false fact2199) (dec_true
    fact2200) (dec_false fact2201) (dec_false fact2202) (dec_true fact2203) (dec_true fact2204)
    (dec_true fact2205) (dec_true fact2206) (dec_true fact2207) (dec_true fact2208) (dec_false
    fact2209) (dec_false fact2211) (dec_false fact2210) (dec_false fact2212) (dec_false fact2213)
    (dec_false fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217) (dec_false
    fact2218) (dec_false fact2219) (dec_true fact2220) (dec_false fact2221) (dec_true fact2222)

/-- Existence of the indicated topological profile. -/
theorem existsRow1029 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153280 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.InterlockingInterval))), inferInstance, realises1029⟩
-- 100000000011000000100000000101: wedge(integer-broom, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1046 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine))) := ⟨fact2223, fact2224,
    fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2231, fact2232, fact2233,
    fact2234, fact2235, fact2236, fact2237, fact2238, fact2241, fact2240, fact2242, fact2243,
    fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251, fact2252,
    fact2253⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1046 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.KhalimskyLine)) = (fun i ↦ (671353857 :
    Nat).testBit i.val) :=
  Core.mk_realises 671353857 (dec_true fact2223) (dec_false fact2224) (dec_false fact2225)
    (dec_false fact2226) (dec_false fact2227) (dec_false fact2228) (dec_false fact2229) (dec_false
    fact2230) (dec_false fact2231) (dec_false fact2232) (dec_true fact2233) (dec_true fact2234)
    (dec_false fact2235) (dec_false fact2236) (dec_false fact2237) (dec_false fact2238) (dec_false
    fact2241) (dec_false fact2240) (dec_true fact2242) (dec_false fact2243) (dec_false fact2244)
    (dec_false fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false
    fact2249) (dec_false fact2250) (dec_true fact2251) (dec_false fact2252) (dec_true fact2253)

/-- Existence of the indicated topological profile. -/
theorem existsRow1046 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671353857 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.KhalimskyLine)), inferInstance, realises1046⟩
-- 100000000011010000100000000101: wedge(khalimsky-line, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1055 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) := ⟨fact2254, fact2255,
    fact2256, fact2257, fact2258, fact2259, fact2260, fact2261, fact2262, fact2263, fact2264,
    fact2265, fact2266, fact2267, fact2268, fact2269, fact2271, fact2270, fact2272, fact2273,
    fact2274, fact2275, fact2276, fact2277, fact2278, fact2279, fact2280, fact2281, fact2282,
    fact2283⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1055 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) = (fun i ↦ (671362049 : Nat).testBit i.val) :=
  Core.mk_realises 671362049 (dec_true fact2254) (dec_false fact2255) (dec_false fact2256)
    (dec_false fact2257) (dec_false fact2258) (dec_false fact2259) (dec_false fact2260) (dec_false
    fact2261) (dec_false fact2262) (dec_false fact2263) (dec_true fact2264) (dec_true fact2265)
    (dec_false fact2266) (dec_true fact2267) (dec_false fact2268) (dec_false fact2269) (dec_false
    fact2271) (dec_false fact2270) (dec_true fact2272) (dec_false fact2273) (dec_false fact2274)
    (dec_false fact2275) (dec_false fact2276) (dec_false fact2277) (dec_false fact2278) (dec_false
    fact2279) (dec_false fact2280) (dec_true fact2281) (dec_false fact2282) (dec_true fact2283)

/-- Existence of the indicated topological profile. -/
theorem existsRow1055 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671362049 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))), inferInstance, realises1055⟩
-- 000000000011011000100000000101: product(indiscrete-pair, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1060 : (¬(T0Space ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(T1Space ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space ((WithTopology Bool
    ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyRegularSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine))) ∧ (TopologyByExample.PathPreconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine))) ∧ (LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine)))) ∧ (ParacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.KhalimskyLine))) := ⟨fact2284, fact2285, fact2286, fact2287, fact2288,
    fact2289, fact2290, fact2291, fact2292, fact2293, fact2294, fact2295, fact2299, fact2300,
    fact2301, fact2304, fact2305, fact2306, fact2307, fact2308, fact2309, fact2310, fact2311,
    fact2312, fact2297, fact2313, fact2314, fact2315, fact2316, fact2317⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1060 : Core.studyRow ((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)) =
    (fun i ↦ (671378432 : Nat).testBit i.val) :=
  Core.mk_realises 671378432 (dec_false fact2284) (dec_false fact2285) (dec_false fact2286)
    (dec_false fact2287) (dec_false fact2288) (dec_false fact2289) (dec_false fact2290) (dec_false
    fact2291) (dec_false fact2292) (dec_false fact2293) (dec_true fact2294) (dec_true fact2295)
    (dec_false fact2299) (dec_true fact2300) (dec_true fact2301) (dec_false fact2304) (dec_false
    fact2305) (dec_false fact2306) (dec_true fact2307) (dec_false fact2308) (dec_false fact2309)
    (dec_false fact2310) (dec_false fact2311) (dec_false fact2312) (dec_false fact2297) (dec_false
    fact2313) (dec_false fact2314) (dec_true fact2315) (dec_false fact2316) (dec_true fact2317)

/-- Existence of the indicated topological profile. -/
theorem existsRow1060 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671378432 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.KhalimskyLine)), inferInstance, realises1060⟩
-- 100000000000000000000001000101: sum(khalimsky-sequence-interval, khalimsky-sequence-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1116 : (T0Space ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (¬(T1Space
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(T2Space
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(T25Space
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.KhalimskySequenceInterval)
    ⊕ (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(NormalSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.KhalimskySequenceInterval)
    ⊕ (TopologyByExample.KhalimskySequenceInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval))) ∧ (¬(CompactSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)))) ∧ (ParacompactSpace
    ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval))) := ⟨fact2318, fact2319, fact2320, fact2321,
    fact2322, fact2323, fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330,
    fact2331, fact2332, fact2334, fact2335, fact2339, fact2340, fact2342, fact2343, fact2345,
    fact2348, fact2337, fact2349, fact2350, fact2351, fact2352, fact2338, fact2336⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1116 : Core.studyRow ((TopologyByExample.KhalimskySequenceInterval) ⊕
    (TopologyByExample.KhalimskySequenceInterval)) = (fun i ↦ (679477249 : Nat).testBit i.val) :=
  Core.mk_realises 679477249 (dec_true fact2318) (dec_false fact2319) (dec_false fact2320)
    (dec_false fact2321) (dec_false fact2322) (dec_false fact2323) (dec_false fact2324) (dec_false
    fact2325) (dec_false fact2326) (dec_false fact2327) (dec_false fact2328) (dec_false fact2329)
    (dec_false fact2330) (dec_false fact2331) (dec_false fact2332) (dec_false fact2334) (dec_false
    fact2335) (dec_false fact2339) (dec_false fact2340) (dec_false fact2342) (dec_false fact2343)
    (dec_false fact2345) (dec_false fact2348) (dec_true fact2337) (dec_false fact2349) (dec_false
    fact2350) (dec_false fact2351) (dec_true fact2352) (dec_false fact2338) (dec_true fact2336)

/-- Existence of the indicated topological profile. -/
theorem existsRow1116 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679477249 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskySequenceInterval) ⊕ (TopologyByExample.KhalimskySequenceInterval)),
    inferInstance, realises1116⟩
-- 100000000010000000000001000101: khalimsky-sequence-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1119 : (T0Space TopologyByExample.KhalimskySequenceInterval) ∧ (¬(T1Space
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(T2Space
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(T25Space
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(RegularSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(NormalSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (PreconnectedSpace
    TopologyByExample.KhalimskySequenceInterval) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KhalimskySequenceInterval)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KhalimskySequenceInterval)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KhalimskySequenceInterval))
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.KhalimskySequenceInterval)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.KhalimskySequenceInterval)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.KhalimskySequenceInterval)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.KhalimskySequenceInterval) ∧
    (¬(DiscreteTopology TopologyByExample.KhalimskySequenceInterval)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.KhalimskySequenceInterval)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.KhalimskySequenceInterval)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.KhalimskySequenceInterval) ∧
    (¬(CompactSpace TopologyByExample.KhalimskySequenceInterval)) ∧ (ParacompactSpace
    TopologyByExample.KhalimskySequenceInterval) := ⟨fact1919, fact1926, fact1930, fact1932,
    fact1934, fact1936, fact1938, fact1929, fact1941, fact1943, fact1921, fact2353, fact2354,
    fact1923, fact1949, fact2333, fact2355, fact2356, fact1922, fact2341, fact1925, fact2344,
    fact2347, fact1918, fact1924, fact1961, fact1964, fact1967, fact1969, fact1928⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1119 : Core.studyRow (TopologyByExample.KhalimskySequenceInterval) = (fun i ↦
    (679478273 : Nat).testBit i.val) :=
  Core.mk_realises 679478273 (dec_true fact1919) (dec_false fact1926) (dec_false fact1930)
    (dec_false fact1932) (dec_false fact1934) (dec_false fact1936) (dec_false fact1938) (dec_false
    fact1929) (dec_false fact1941) (dec_false fact1943) (dec_true fact1921) (dec_false fact2353)
    (dec_false fact2354) (dec_false fact1923) (dec_false fact1949) (dec_false fact2333) (dec_false
    fact2355) (dec_false fact2356) (dec_false fact1922) (dec_false fact2341) (dec_false fact1925)
    (dec_false fact2344) (dec_false fact2347) (dec_true fact1918) (dec_false fact1924) (dec_false
    fact1961) (dec_false fact1964) (dec_true fact1967) (dec_false fact1969) (dec_true fact1928)

/-- Existence of the indicated topological profile. -/
theorem existsRow1119 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679478273 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KhalimskySequenceInterval), inferInstance, realises1119⟩
-- 100000000000010000000001000101: sum(khalimsky-line, khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1120 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(CompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.KhalimskyOmegaOne))) := ⟨fact2357, fact2358, fact2359, fact2360, fact2361,
    fact2362, fact2363, fact2364, fact2365, fact2366, fact2368, fact2369, fact2370, fact2371,
    fact2372, fact2373, fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2380,
    fact2381, fact2382, fact2383, fact2384, fact2385, fact2386, fact2387⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1120 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦ (679485441 : Nat).testBit i.val) :=
  Core.mk_realises 679485441 (dec_true fact2357) (dec_false fact2358) (dec_false fact2359)
    (dec_false fact2360) (dec_false fact2361) (dec_false fact2362) (dec_false fact2363) (dec_false
    fact2364) (dec_false fact2365) (dec_false fact2366) (dec_false fact2368) (dec_false fact2369)
    (dec_false fact2370) (dec_true fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false
    fact2374) (dec_false fact2375) (dec_false fact2376) (dec_false fact2377) (dec_false fact2378)
    (dec_false fact2379) (dec_false fact2380) (dec_true fact2381) (dec_false fact2382) (dec_false
    fact2383) (dec_false fact2384) (dec_true fact2385) (dec_false fact2386) (dec_true fact2387)

/-- Existence of the indicated topological profile. -/
theorem existsRow1120 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679485441 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyOmegaOne)), inferInstance,
    realises1120⟩
-- 100000010000010000000001000101: sum(discrete-naturals, open-extension(khalimsky-omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1121 : (T0Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T1Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T2Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T25Space ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(RegularSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(CompletelyRegularSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (NormalSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyNormalSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(PerfectlyNormalSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(PreconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (LocallyConnectedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ)
    ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TotallySeparatedSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(ZeroDimensionalSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (TopologyByExample.ScatteredSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompactSpace ((ℕ) ⊕
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (ParacompactSpace
    ((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) := ⟨fact2388,
    fact2389, fact2390, fact2391, fact2392, fact2393, fact2394, fact2395, fact2396, fact2397,
    fact2401, fact2402, fact2403, fact2398, fact2404, fact2405, fact2406, fact2407, fact2400,
    fact2408, fact2409, fact2410, fact2411, fact2399, fact2412, fact2413, fact2414, fact2415,
    fact2416, fact2417⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1121 : Core.studyRow ((ℕ) ⊕ (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) = (fun i ↦ (679485569 : Nat).testBit i.val) :=
  Core.mk_realises 679485569 (dec_true fact2388) (dec_false fact2389) (dec_false fact2390)
    (dec_false fact2391) (dec_false fact2392) (dec_false fact2393) (dec_false fact2394) (dec_true
    fact2395) (dec_false fact2396) (dec_false fact2397) (dec_false fact2401) (dec_false fact2402)
    (dec_false fact2403) (dec_true fact2398) (dec_false fact2404) (dec_false fact2405) (dec_false
    fact2406) (dec_false fact2407) (dec_false fact2400) (dec_false fact2408) (dec_false fact2409)
    (dec_false fact2410) (dec_false fact2411) (dec_true fact2399) (dec_false fact2412) (dec_false
    fact2413) (dec_false fact2414) (dec_true fact2415) (dec_false fact2416) (dec_true fact2417)

/-- Existence of the indicated topological profile. -/
theorem existsRow1121 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679485569 : Nat).testBit i.val) :=
  ⟨((ℕ) ⊕ (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))), inferInstance,
    realises1121⟩
-- 100000000000011000000001000101: sum(khalimsky-line, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1122 : (T0Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.KhalimskyLine)
    ⊕ (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)))) ∧ (ParacompactSpace ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine))) := ⟨fact2418, fact2419, fact2420, fact2421, fact2422,
    fact2423, fact2424, fact2425, fact2426, fact2427, fact2428, fact2429, fact2430, fact2431,
    fact2432, fact2433, fact2434, fact2435, fact2436, fact2437, fact2438, fact2439, fact2440,
    fact2441, fact2442, fact2443, fact2444, fact2445, fact2446, fact2447⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1122 : Core.studyRow ((TopologyByExample.KhalimskyLine) ⊕
    (TopologyByExample.KhalimskyLine)) = (fun i ↦ (679501825 : Nat).testBit i.val) :=
  Core.mk_realises 679501825 (dec_true fact2418) (dec_false fact2419) (dec_false fact2420)
    (dec_false fact2421) (dec_false fact2422) (dec_false fact2423) (dec_false fact2424) (dec_false
    fact2425) (dec_false fact2426) (dec_false fact2427) (dec_false fact2428) (dec_false fact2429)
    (dec_false fact2430) (dec_true fact2431) (dec_true fact2432) (dec_false fact2433) (dec_false
    fact2434) (dec_false fact2435) (dec_false fact2436) (dec_false fact2437) (dec_false fact2438)
    (dec_false fact2439) (dec_false fact2440) (dec_true fact2441) (dec_false fact2442) (dec_false
    fact2443) (dec_false fact2444) (dec_true fact2445) (dec_false fact2446) (dec_true fact2447)

/-- Existence of the indicated topological profile. -/
theorem existsRow1122 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679501825 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyLine) ⊕ (TopologyByExample.KhalimskyLine)), inferInstance,
    realises1122⟩
-- 100000000010010000100001000101: wedge(khalimsky-line, khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1127 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne))) := ⟨fact2448, fact2449, fact2450, fact2451, fact2452,
    fact2453, fact2454, fact2455, fact2456, fact2457, fact2458, fact2459, fact2460, fact2461,
    fact2462, fact2463, fact2464, fact2465, fact2466, fact2467, fact2468, fact2469, fact2470,
    fact2471, fact2472, fact2473, fact2474, fact2475, fact2476, fact2477⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1127 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦ (679748609
    : Nat).testBit i.val) :=
  Core.mk_realises 679748609 (dec_true fact2448) (dec_false fact2449) (dec_false fact2450)
    (dec_false fact2451) (dec_false fact2452) (dec_false fact2453) (dec_false fact2454) (dec_false
    fact2455) (dec_false fact2456) (dec_false fact2457) (dec_true fact2458) (dec_false fact2459)
    (dec_false fact2460) (dec_true fact2461) (dec_false fact2462) (dec_false fact2463) (dec_false
    fact2464) (dec_false fact2465) (dec_true fact2466) (dec_false fact2467) (dec_false fact2468)
    (dec_false fact2469) (dec_false fact2470) (dec_true fact2471) (dec_false fact2472) (dec_false
    fact2473) (dec_false fact2474) (dec_true fact2475) (dec_false fact2476) (dec_true fact2477)

/-- Existence of the indicated topological profile. -/
theorem existsRow1127 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679748609 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.KhalimskyOmegaOne)), inferInstance, realises1127⟩
-- 100000000011010000100001000101: wedge(khalimsky-line, open-extension(khalimsky-omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1128 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) := ⟨fact2478,
    fact2479, fact2480, fact2481, fact2482, fact2483, fact2484, fact2485, fact2486, fact2487,
    fact2488, fact2489, fact2490, fact2491, fact2492, fact2493, fact2495, fact2494, fact2496,
    fact2497, fact2498, fact2499, fact2500, fact2501, fact2502, fact2503, fact2504, fact2505,
    fact2506, fact2507⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1128 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) = (fun i ↦ (679750657 : Nat).testBit i.val) :=
  Core.mk_realises 679750657 (dec_true fact2478) (dec_false fact2479) (dec_false fact2480)
    (dec_false fact2481) (dec_false fact2482) (dec_false fact2483) (dec_false fact2484) (dec_false
    fact2485) (dec_false fact2486) (dec_false fact2487) (dec_true fact2488) (dec_true fact2489)
    (dec_false fact2490) (dec_true fact2491) (dec_false fact2492) (dec_false fact2493) (dec_false
    fact2495) (dec_false fact2494) (dec_true fact2496) (dec_false fact2497) (dec_false fact2498)
    (dec_false fact2499) (dec_false fact2500) (dec_true fact2501) (dec_false fact2502) (dec_false
    fact2503) (dec_false fact2504) (dec_true fact2505) (dec_false fact2506) (dec_true fact2507)

/-- Existence of the indicated topological profile. -/
theorem existsRow1128 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679750657 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))), inferInstance,
    realises1128⟩
-- 100000000011011000100001000101: khalimsky-line

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1129 : (T0Space TopologyByExample.KhalimskyLine) ∧ (¬(T1Space
    TopologyByExample.KhalimskyLine)) ∧ (¬(T2Space TopologyByExample.KhalimskyLine)) ∧ (¬(T25Space
    TopologyByExample.KhalimskyLine)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.KhalimskyLine)) ∧ (¬(RegularSpace TopologyByExample.KhalimskyLine)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.KhalimskyLine)) ∧ (¬(NormalSpace
    TopologyByExample.KhalimskyLine)) ∧ (¬(CompletelyNormalSpace TopologyByExample.KhalimskyLine))
    ∧ (¬(PerfectlyNormalSpace TopologyByExample.KhalimskyLine)) ∧ (PreconnectedSpace
    TopologyByExample.KhalimskyLine) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.KhalimskyLine) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.KhalimskyLine)) ∧ (LocallyConnectedSpace TopologyByExample.KhalimskyLine) ∧
    (LocallyPathConnectedSpace TopologyByExample.KhalimskyLine) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.KhalimskyLine)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.KhalimskyLine)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.KhalimskyLine)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.KhalimskyLine) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.KhalimskyLine)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.KhalimskyLine)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KhalimskyLine)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.KhalimskyLine)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.KhalimskyLine) ∧ (¬(DiscreteTopology
    TopologyByExample.KhalimskyLine)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KhalimskyLine)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KhalimskyLine)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KhalimskyLine) ∧ (¬(CompactSpace TopologyByExample.KhalimskyLine)) ∧
    (ParacompactSpace TopologyByExample.KhalimskyLine) := ⟨Shared03.fact533, Shared03.fact550,
    Shared03.fact529, Shared03.fact553, Shared03.fact534, Shared03.fact548, Shared03.fact535,
    Shared03.fact528, Shared03.fact532, Shared03.fact547, Shared03.fact524, Shared03.fact546,
    Shared03.fact519, Shared03.fact545, Shared03.fact544, Shared03.fact543, Shared03.fact517,
    Shared03.fact540, Shared03.fact526, Shared03.fact551, Shared03.fact549, Shared03.fact552,
    Shared03.fact554, Shared03.fact516, Shared03.fact538, Shared03.fact530, Shared03.fact531,
    Shared03.fact537, Shared03.fact522, Shared03.fact523⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1129 : Core.studyRow (TopologyByExample.KhalimskyLine) = (fun i ↦ (679767041 :
    Nat).testBit i.val) :=
  Core.mk_realises 679767041 (dec_true Shared03.fact533) (dec_false Shared03.fact550) (dec_false
    Shared03.fact529) (dec_false Shared03.fact553) (dec_false Shared03.fact534) (dec_false
    Shared03.fact548) (dec_false Shared03.fact535) (dec_false Shared03.fact528) (dec_false
    Shared03.fact532) (dec_false Shared03.fact547) (dec_true Shared03.fact524) (dec_true
    Shared03.fact546) (dec_false Shared03.fact519) (dec_true Shared03.fact545) (dec_true
    Shared03.fact544) (dec_false Shared03.fact543) (dec_false Shared03.fact517) (dec_false
    Shared03.fact540) (dec_true Shared03.fact526) (dec_false Shared03.fact551) (dec_false
    Shared03.fact549) (dec_false Shared03.fact552) (dec_false Shared03.fact554) (dec_true
    Shared03.fact516) (dec_false Shared03.fact538) (dec_false Shared03.fact530) (dec_false
    Shared03.fact531) (dec_true Shared03.fact537) (dec_false Shared03.fact522) (dec_true
    Shared03.fact523)

/-- Existence of the indicated topological profile. -/
theorem existsRow1129 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (679767041 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KhalimskyLine), inferInstance, realises1129⟩
-- 000000010011010000000000000111: indiscrete-loop-blowup(open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1237 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) := ⟨fact2508, fact2509, fact2513, fact2514, fact2515,
    fact2512, fact2516, fact2517, fact2518, fact2519, fact2520, fact2521, fact2522, fact2523,
    fact2524, fact2525, fact2526, fact2527, fact2528, fact2529, fact2530, fact2531, fact2532,
    fact2533, fact2534, fact2535, fact2536, fact2537, fact2538, fact2539⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1237 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) = (fun i ↦ (939535488 :
    Nat).testBit i.val) :=
  Core.mk_realises 939535488 (dec_false fact2508) (dec_false fact2509) (dec_false fact2513)
    (dec_false fact2514) (dec_false fact2515) (dec_false fact2512) (dec_false fact2516) (dec_true
    fact2517) (dec_false fact2518) (dec_false fact2519) (dec_true fact2520) (dec_true fact2521)
    (dec_false fact2522) (dec_true fact2523) (dec_false fact2524) (dec_false fact2525) (dec_false
    fact2526) (dec_false fact2527) (dec_false fact2528) (dec_false fact2529) (dec_false fact2530)
    (dec_false fact2531) (dec_false fact2532) (dec_false fact2533) (dec_false fact2534) (dec_false
    fact2535) (dec_false fact2536) (dec_true fact2537) (dec_true fact2538) (dec_true fact2539)

/-- Existence of the indicated topological profile. -/
theorem existsRow1237 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535488 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))), inferInstance, realises1237⟩
-- 100000000011110000000000000111: uniform-cone(khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1244 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne))) := ⟨fact2540, fact2541,
    fact2542, fact2543, fact2544, fact2545, fact2546, fact2547, fact2548, fact2549, fact2551,
    fact2550, fact2552, fact2553, fact2554, fact2555, fact2556, fact2557, fact2558, fact2559,
    fact2560, fact2561, fact2562, fact2563, fact2565, fact2564, fact2566, fact2567, fact2568,
    fact2569⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1244 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦ (939539457 : Nat).testBit i.val) :=
  Core.mk_realises 939539457 (dec_true fact2540) (dec_false fact2541) (dec_false fact2542)
    (dec_false fact2543) (dec_false fact2544) (dec_false fact2545) (dec_false fact2546) (dec_false
    fact2547) (dec_false fact2548) (dec_false fact2549) (dec_true fact2551) (dec_true fact2550)
    (dec_true fact2552) (dec_true fact2553) (dec_false fact2554) (dec_false fact2555) (dec_false
    fact2556) (dec_false fact2557) (dec_false fact2558) (dec_false fact2559) (dec_false fact2560)
    (dec_false fact2561) (dec_false fact2562) (dec_false fact2563) (dec_false fact2565) (dec_false
    fact2564) (dec_false fact2566) (dec_true fact2567) (dec_true fact2568) (dec_true fact2569)

/-- Existence of the indicated topological profile. -/
theorem existsRow1244 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539457 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.KhalimskyOmegaOne)), inferInstance,
    realises1244⟩
-- 100000000010010000100000000111: countable-power(khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1330 : (T0Space (ℕ → (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(RegularSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyRegularSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(NormalSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyNormalSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(PerfectlyNormalSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (PreconnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (LocallyConnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (ℕ
    → (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallySeparatedSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ScatteredSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(DiscreteTopology (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (CompactSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (ParacompactSpace (ℕ →
    (TopologyByExample.KhalimskyOmegaOne))) := ⟨fact2570, fact2571, fact2572, fact2573, fact2574,
    fact2575, fact2576, fact2577, fact2578, fact2579, fact2580, fact2581, fact2582, fact2583,
    fact2584, fact2585, fact2588, fact2587, fact2589, fact2590, fact2591, fact2592, fact2593,
    fact2594, fact2595, fact2596, fact2597, fact2601, fact2598, fact2602⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1330 : Core.studyRow (ℕ → (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦
    (939795457 : Nat).testBit i.val) :=
  Core.mk_realises 939795457 (dec_true fact2570) (dec_false fact2571) (dec_false fact2572)
    (dec_false fact2573) (dec_false fact2574) (dec_false fact2575) (dec_false fact2576) (dec_false
    fact2577) (dec_false fact2578) (dec_false fact2579) (dec_true fact2580) (dec_false fact2581)
    (dec_false fact2582) (dec_true fact2583) (dec_false fact2584) (dec_false fact2585) (dec_false
    fact2588) (dec_false fact2587) (dec_true fact2589) (dec_false fact2590) (dec_false fact2591)
    (dec_false fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2595) (dec_false
    fact2596) (dec_false fact2597) (dec_true fact2601) (dec_true fact2598) (dec_true fact2602)

/-- Existence of the indicated topological profile. -/
theorem existsRow1330 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939795457 : Nat).testBit i.val) :=
  ⟨(ℕ → (TopologyByExample.KhalimskyOmegaOne)), inferInstance, realises1330⟩
-- 000000010011010000100000000111: open-extension(product(indiscrete-pair, kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1335 : (¬(T0Space (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))))) ∧ (¬(T1Space (TopologyByExample.OpenExtension ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (NormalSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension ((WithTopology Bool ⊤)
    × (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension ((WithTopology
    Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace)))) :=
    ⟨fact2603, fact2605, fact2606, fact2607, fact2608, fact2609, fact2610, fact2611, fact2612,
    fact2613, fact2614, fact2615, fact2620, fact2621, fact2622, fact2623, fact2624, fact2625,
    fact2626, fact2627, fact2628, fact2629, fact2630, fact2631, fact2618, fact2632, fact2633,
    fact2635, fact2636, fact2637⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1335 : Core.studyRow (TopologyByExample.OpenExtension ((WithTopology Bool ⊤) ×
    (TopologyByExample.KirchSpace))) = (fun i ↦ (939797632 : Nat).testBit i.val) :=
  Core.mk_realises 939797632 (dec_false fact2603) (dec_false fact2605) (dec_false fact2606)
    (dec_false fact2607) (dec_false fact2608) (dec_false fact2609) (dec_false fact2610) (dec_true
    fact2611) (dec_false fact2612) (dec_false fact2613) (dec_true fact2614) (dec_true fact2615)
    (dec_false fact2620) (dec_true fact2621) (dec_false fact2622) (dec_false fact2623) (dec_false
    fact2624) (dec_false fact2625) (dec_true fact2626) (dec_false fact2627) (dec_false fact2628)
    (dec_false fact2629) (dec_false fact2630) (dec_false fact2631) (dec_false fact2618) (dec_false
    fact2632) (dec_false fact2633) (dec_true fact2635) (dec_true fact2636) (dec_true fact2637)

/-- Existence of the indicated topological profile. -/
theorem existsRow1335 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797632 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension ((WithTopology Bool ⊤) × (TopologyByExample.KirchSpace))),
    inferInstance, realises1335⟩
-- 100000010011010000100000000111: open-extension(kirch-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1336 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) ∧
    (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))) := ⟨Shared02.fact840,
    Shared02.fact841, Shared02.fact842, Shared02.fact846, Shared02.fact817, Shared02.fact835,
    Shared02.fact812, Shared02.fact831, Shared02.fact811, Shared02.fact834, Shared02.fact813,
    Shared02.fact833, Shared02.fact802, Shared02.fact827, Shared02.fact829, Shared02.fact825,
    fact2638, fact1300, Shared02.fact838, Shared02.fact844, Shared02.fact843, Shared02.fact845,
    Shared02.fact847, Shared02.fact837, Shared02.fact816, Shared02.fact830, Shared02.fact804,
    Shared02.fact815, Shared02.fact803, Shared02.fact832⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1336 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)) = (fun i ↦ (939797633 : Nat).testBit i.val) :=
  Core.mk_realises 939797633 (dec_true Shared02.fact840) (dec_false Shared02.fact841) (dec_false
    Shared02.fact842) (dec_false Shared02.fact846) (dec_false Shared02.fact817) (dec_false
    Shared02.fact835) (dec_false Shared02.fact812) (dec_true Shared02.fact831) (dec_false
    Shared02.fact811) (dec_false Shared02.fact834) (dec_true Shared02.fact813) (dec_true
    Shared02.fact833) (dec_false Shared02.fact802) (dec_true Shared02.fact827) (dec_false
    Shared02.fact829) (dec_false Shared02.fact825) (dec_false fact2638) (dec_false fact1300)
    (dec_true Shared02.fact838) (dec_false Shared02.fact844) (dec_false Shared02.fact843)
    (dec_false Shared02.fact845) (dec_false Shared02.fact847) (dec_false Shared02.fact837)
    (dec_false Shared02.fact816) (dec_false Shared02.fact830) (dec_false Shared02.fact804)
    (dec_true Shared02.fact815) (dec_true Shared02.fact803) (dec_true Shared02.fact832)

/-- Existence of the indicated topological profile. -/
theorem existsRow1336 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797633 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)), inferInstance, realises1336⟩
-- 100000000000010000000001000111: sum(khalimsky-omega-one, khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1412 : (T0Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(RegularSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(NormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (CompactSpace ((TopologyByExample.KhalimskyOmegaOne)
    ⊕ (TopologyByExample.KhalimskyOmegaOne))) ∧ (ParacompactSpace
    ((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne))) := ⟨fact2639,
    fact2640, fact2641, fact2642, fact2643, fact2644, fact2645, fact2646, fact2647, fact2648,
    fact2649, fact2650, fact2651, fact2652, fact2653, fact2654, fact2655, fact2656, fact2657,
    fact2658, fact2659, fact2660, fact2661, fact2662, fact2663, fact2664, fact2665, fact2666,
    fact2667, fact2668⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1412 : Core.studyRow ((TopologyByExample.KhalimskyOmegaOne) ⊕
    (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦ (947920897 : Nat).testBit i.val) :=
  Core.mk_realises 947920897 (dec_true fact2639) (dec_false fact2640) (dec_false fact2641)
    (dec_false fact2642) (dec_false fact2643) (dec_false fact2644) (dec_false fact2645) (dec_false
    fact2646) (dec_false fact2647) (dec_false fact2648) (dec_false fact2649) (dec_false fact2650)
    (dec_false fact2651) (dec_true fact2652) (dec_false fact2653) (dec_false fact2654) (dec_false
    fact2655) (dec_false fact2656) (dec_false fact2657) (dec_false fact2658) (dec_false fact2659)
    (dec_false fact2660) (dec_false fact2661) (dec_true fact2662) (dec_false fact2663) (dec_false
    fact2664) (dec_false fact2665) (dec_true fact2666) (dec_true fact2667) (dec_true fact2668)

/-- Existence of the indicated topological profile. -/
theorem existsRow1412 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947920897 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.KhalimskyOmegaOne) ⊕ (TopologyByExample.KhalimskyOmegaOne)), inferInstance,
    realises1412⟩
-- 100000000010000000100001000111: wedge( khalimsky-omega-one, open-extension( open-extension(
--   irregular-lattice)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1417 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) := ⟨fact2669, fact2670, fact2671, fact2672, fact2673,
    fact2674, fact2675, fact2676, fact2677, fact2678, fact2679, fact2680, fact2682, fact2683,
    fact2684, fact2685, fact2688, fact2689, fact2690, fact2691, fact2692, fact2693, fact2694,
    fact2695, fact2696, fact2697, fact2698, fact2699, fact2700, fact2701⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1417 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyOmegaOne) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))) = (fun i ↦ (948175873
    : Nat).testBit i.val) :=
  Core.mk_realises 948175873 (dec_true fact2669) (dec_false fact2670) (dec_false fact2671)
    (dec_false fact2672) (dec_false fact2673) (dec_false fact2674) (dec_false fact2675) (dec_false
    fact2676) (dec_false fact2677) (dec_false fact2678) (dec_true fact2679) (dec_false fact2680)
    (dec_false fact2682) (dec_false fact2683) (dec_false fact2684) (dec_false fact2685) (dec_false
    fact2688) (dec_false fact2689) (dec_true fact2690) (dec_false fact2691) (dec_false fact2692)
    (dec_false fact2693) (dec_false fact2694) (dec_true fact2695) (dec_false fact2696) (dec_false
    fact2697) (dec_false fact2698) (dec_true fact2699) (dec_true fact2700) (dec_true fact2701)

/-- Existence of the indicated topological profile. -/
theorem existsRow1417 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948175873 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyOmegaOne)
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))), inferInstance, realises1417⟩
-- 100000000010010000100001000111: khalimsky-omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1421 : (T0Space TopologyByExample.KhalimskyOmegaOne) ∧ (¬(T1Space
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(T2Space TopologyByExample.KhalimskyOmegaOne)) ∧
    (¬(T25Space TopologyByExample.KhalimskyOmegaOne)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.KhalimskyOmegaOne)) ∧
    (¬(RegularSpace TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(NormalSpace TopologyByExample.KhalimskyOmegaOne)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (PreconnectedSpace TopologyByExample.KhalimskyOmegaOne)
    ∧ (¬(TopologyByExample.PathPreconnectedSpace TopologyByExample.KhalimskyOmegaOne)) ∧
    (¬(TopologyByExample.ArcConnectedSpace TopologyByExample.KhalimskyOmegaOne)) ∧
    (LocallyConnectedSpace TopologyByExample.KhalimskyOmegaOne) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.KhalimskyOmegaOne)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.KhalimskyOmegaOne) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.KhalimskyOmegaOne) ∧ (¬(DiscreteTopology
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.KhalimskyOmegaOne)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.KhalimskyOmegaOne) ∧ (CompactSpace TopologyByExample.KhalimskyOmegaOne) ∧
    (ParacompactSpace TopologyByExample.KhalimskyOmegaOne) := ⟨Shared03.fact901, Shared00.fact532,
    Shared00.fact524, Shared00.fact534, Shared00.fact522, Shared00.fact528, Shared00.fact515,
    Shared03.fact877, Shared03.fact878, Shared00.fact527, Shared03.fact886, Shared03.fact887,
    fact2681, Shared03.fact891, Shared03.fact888, Shared03.fact889, Shared00.fact503, fact2702,
    Shared00.fact513, Shared00.fact530, Shared00.fact531, Shared00.fact533, Shared00.fact519,
    Shared03.fact869, Shared00.fact520, Shared00.fact525, Shared00.fact509, Shared00.fact518,
    Shared00.fact504, Shared00.fact526⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1421 : Core.studyRow (TopologyByExample.KhalimskyOmegaOne) = (fun i ↦ (948184065 :
    Nat).testBit i.val) :=
  Core.mk_realises 948184065 (dec_true Shared03.fact901) (dec_false Shared00.fact532) (dec_false
    Shared00.fact524) (dec_false Shared00.fact534) (dec_false Shared00.fact522) (dec_false
    Shared00.fact528) (dec_false Shared00.fact515) (dec_false Shared03.fact877) (dec_false
    Shared03.fact878) (dec_false Shared00.fact527) (dec_true Shared03.fact886) (dec_false
    Shared03.fact887) (dec_false fact2681) (dec_true Shared03.fact891) (dec_false Shared03.fact888)
    (dec_false Shared03.fact889) (dec_false Shared00.fact503) (dec_false fact2702) (dec_true
    Shared00.fact513) (dec_false Shared00.fact530) (dec_false Shared00.fact531) (dec_false
    Shared00.fact533) (dec_false Shared00.fact519) (dec_true Shared03.fact869) (dec_false
    Shared00.fact520) (dec_false Shared00.fact525) (dec_false Shared00.fact509) (dec_true
    Shared00.fact518) (dec_true Shared00.fact504) (dec_true Shared00.fact526)

/-- Existence of the indicated topological profile. -/
theorem existsRow1421 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948184065 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.KhalimskyOmegaOne), inferInstance, realises1421⟩
-- 100000010011010000100001000111: open-extension(khalimsky-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1423 : (T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(T1Space (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (NormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne))) := ⟨Shared03.fact902, Shared03.fact903,
    Shared03.fact904, Shared03.fact908, Shared03.fact884, Shared03.fact899, Shared03.fact880,
    Shared03.fact895, Shared03.fact879, Shared03.fact898, Shared03.fact881, Shared03.fact897,
    Shared03.fact874, Shared03.fact892, Shared03.fact893, Shared03.fact890, fact2703, fact2704,
    Shared03.fact900, Shared03.fact906, Shared03.fact905, Shared03.fact907, Shared03.fact909,
    Shared03.fact870, Shared03.fact872, Shared03.fact894, Shared03.fact876, Shared03.fact883,
    Shared03.fact875, Shared03.fact896⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1423 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) = (fun i ↦ (948186241 : Nat).testBit i.val) :=
  Core.mk_realises 948186241 (dec_true Shared03.fact902) (dec_false Shared03.fact903) (dec_false
    Shared03.fact904) (dec_false Shared03.fact908) (dec_false Shared03.fact884) (dec_false
    Shared03.fact899) (dec_false Shared03.fact880) (dec_true Shared03.fact895) (dec_false
    Shared03.fact879) (dec_false Shared03.fact898) (dec_true Shared03.fact881) (dec_true
    Shared03.fact897) (dec_false Shared03.fact874) (dec_true Shared03.fact892) (dec_false
    Shared03.fact893) (dec_false Shared03.fact890) (dec_false fact2703) (dec_false fact2704)
    (dec_true Shared03.fact900) (dec_false Shared03.fact906) (dec_false Shared03.fact905)
    (dec_false Shared03.fact907) (dec_false Shared03.fact909) (dec_true Shared03.fact870)
    (dec_false Shared03.fact872) (dec_false Shared03.fact894) (dec_false Shared03.fact876)
    (dec_true Shared03.fact883) (dec_true Shared03.fact875) (dec_true Shared03.fact896)

/-- Existence of the indicated topological profile. -/
theorem existsRow1423 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948186241 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne)), inferInstance,
    realises1423⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard07
