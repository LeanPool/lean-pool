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
public import LeanPool.TopologyByExample.Spaces.BaloghSpaces
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CHBouquetProfiles
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.ParacompactCantorChains
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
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
public import LeanPool.TopologyByExample.Spaces.StationaryGraphQuotients
public import LeanPool.TopologyByExample.Spaces.SwingleProfiles
public import LeanPool.TopologyByExample.Spaces.T1NonLocallyConnectedBiconnected
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.ThomasCorkscrew
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
import LeanPool.TopologyByExample.Spaces.UltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.UltrafilterCorkscrewTreeSpaces
public import LeanPool.TopologyByExample.Spaces.UltrafilterRudinDowker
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
import LeanPool.TopologyByExample.Theorems.IntervalGaps
import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
import LeanPool.TopologyByExample.Theorems.LinkedFilterRecursion
import LeanPool.TopologyByExample.Theorems.LowerSetTopology
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.MultipleOriginArcs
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
import LeanPool.TopologyByExample.Theorems.UltrafilterAttachmentTransfers
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard15.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness866 : (T0Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (T1Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(PreconnectedSpace ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOne)
    ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(CompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ParacompactSpace ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact1780, fact1781, fact1782, fact1783, fact1784,
    fact1785, fact1786, fact1787, fact1788, fact1789, fact1791, fact1792, fact1793, fact1794,
    fact1795, fact1796, fact1797, fact1798, fact1799, fact1800, fact1801, fact1802, fact1803,
    fact1804, fact1805, fact1806, fact1807, fact1808, fact1809, fact1810⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises866 : Core.studyRow ((TopologyByExample.OmegaOne) ⊕
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (144179203 : Nat).testBit i.val) :=
  Core.mk_realises 144179203 (dec_true fact1780) (dec_true fact1781) (dec_false fact1782)
    (dec_false fact1783) (dec_false fact1784) (dec_false fact1785) (dec_false fact1786) (dec_false
    fact1787) (dec_false fact1788) (dec_false fact1789) (dec_false fact1791) (dec_false fact1792)
    (dec_false fact1793) (dec_false fact1794) (dec_false fact1795) (dec_false fact1796) (dec_false
    fact1797) (dec_false fact1798) (dec_false fact1799) (dec_true fact1800) (dec_true fact1801)
    (dec_false fact1802) (dec_false fact1803) (dec_true fact1804) (dec_false fact1805) (dec_false
    fact1806) (dec_false fact1807) (dec_true fact1808) (dec_false fact1809) (dec_false fact1810)

/-- Existence of the indicated topological profile. -/
theorem existsRow866 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179203 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOne) ⊕ (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises866⟩
-- 111100000000000000011001000100: sum(irregular-lattice, thomas-corkscrew)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness868 : (T0Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T1Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T2Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (T25Space ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(RegularSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(NormalSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space))) ∧ (¬(CompactSpace
    ((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)))) ∧
    (¬(ParacompactSpace ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)))) := ⟨fact687, fact689, fact691, fact693, fact695,
    fact697, fact699, fact1811, fact1812, fact1813, fact1814, fact1815, fact1816, fact1817,
    fact1818, fact1819, fact1820, fact1821, fact1822, fact716, fact718, fact720, fact1823, fact723,
    fact1824, fact1825, fact1826, fact1827, fact1828, fact1829⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises868 : Core.studyRow ((TopologyByExample.IrregularLattice) ⊕
    (TopologyByExample.ThomasCorkscrew.Space)) = (fun i ↦ (144179215 : Nat).testBit i.val) :=
  Core.mk_realises 144179215 (dec_true fact687) (dec_true fact689) (dec_true fact691) (dec_true
    fact693) (dec_false fact695) (dec_false fact697) (dec_false fact699) (dec_false fact1811)
    (dec_false fact1812) (dec_false fact1813) (dec_false fact1814) (dec_false fact1815) (dec_false
    fact1816) (dec_false fact1817) (dec_false fact1818) (dec_false fact1819) (dec_false fact1820)
    (dec_false fact1821) (dec_false fact1822) (dec_true fact716) (dec_true fact718) (dec_false
    fact720) (dec_false fact1823) (dec_true fact723) (dec_false fact1824) (dec_false fact1825)
    (dec_false fact1826) (dec_true fact1827) (dec_false fact1828) (dec_false fact1829)

/-- Existence of the indicated topological profile. -/
theorem existsRow868 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179215 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.IrregularLattice) ⊕ (TopologyByExample.ThomasCorkscrew.Space)),
    inferInstance, realises868⟩
-- 111101000000000000011001000100: thomas-corkscrew

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness870 : (T0Space TopologyByExample.ThomasCorkscrew.Space) ∧ (T1Space
    TopologyByExample.ThomasCorkscrew.Space) ∧ (T2Space TopologyByExample.ThomasCorkscrew.Space) ∧
    (T25Space TopologyByExample.ThomasCorkscrew.Space) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.ThomasCorkscrew.Space)) ∧
    (RegularSpace TopologyByExample.ThomasCorkscrew.Space) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(NormalSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(PreconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) ∧ (TotallyDisconnectedSpace
    TopologyByExample.ThomasCorkscrew.Space) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.ThomasCorkscrew.Space) ∧ (¬(DiscreteTopology
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.ThomasCorkscrew.Space) ∧ (¬(CompactSpace
    TopologyByExample.ThomasCorkscrew.Space)) ∧ (¬(ParacompactSpace
    TopologyByExample.ThomasCorkscrew.Space)) := ⟨fact640, fact644, fact647, fact646, fact650,
    fact642, fact653, fact658, fact1413, fact1415, fact1830, fact1832, fact1833, fact1426,
    fact1835, fact1834, fact1836, fact1837, fact1831, fact673, fact672, fact676, fact678, fact639,
    fact1425, fact1424, fact1838, fact656, fact1435, fact1446⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises870 : Core.studyRow (TopologyByExample.ThomasCorkscrew.Space) = (fun i ↦
    (144179247 : Nat).testBit i.val) :=
  Core.mk_realises 144179247 (dec_true fact640) (dec_true fact644) (dec_true fact647) (dec_true
    fact646) (dec_false fact650) (dec_true fact642) (dec_false fact653) (dec_false fact658)
    (dec_false fact1413) (dec_false fact1415) (dec_false fact1830) (dec_false fact1832) (dec_false
    fact1833) (dec_false fact1426) (dec_false fact1835) (dec_false fact1834) (dec_false fact1836)
    (dec_false fact1837) (dec_false fact1831) (dec_true fact673) (dec_true fact672) (dec_false
    fact676) (dec_false fact678) (dec_true fact639) (dec_false fact1425) (dec_false fact1424)
    (dec_false fact1838) (dec_true fact656) (dec_false fact1435) (dec_false fact1446)

/-- Existence of the indicated topological profile. -/
theorem existsRow870 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (144179247 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ThomasCorkscrew.Space), inferInstance, realises870⟩
-- 111111110000000000011101000100: sum( stationary-graph-single-quotient,
--   one-point-compactification( mad-psi-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness877 : (T0Space ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (T1Space ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace)))) ∧ (T2Space
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))) ∧
    (T25Space ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))) ∧
    (RegularSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))) ∧
    (NormalSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace)))) ∧ (TotallyDisconnectedSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace)))) ∧
    (TotallySeparatedSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (TopologyByExample.ScatteredSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕
    (OnePoint (TopologyByExample.MADPsiSpace)))) ∧ (¬(CompactSpace
    ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))))) ∧
    (¬(ParacompactSpace ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))))) := ⟨fact1839, fact1840, fact1841, fact1842, fact1843,
    fact1844, fact1845, fact1846, fact1847, fact1848, fact1851, fact1854, fact1855, fact1856,
    fact1857, fact1858, fact1859, fact1860, fact1853, fact1861, fact1849, fact1862, fact1863,
    fact1852, fact1850, fact1864, fact1865, fact1867, fact1868, fact1869⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises877 : Core.studyRow ((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint
    (TopologyByExample.MADPsiSpace))) = (fun i ↦ (146276607 : Nat).testBit i.val) :=
  Core.mk_realises 146276607 (dec_true fact1839) (dec_true fact1840) (dec_true fact1841) (dec_true
    fact1842) (dec_true fact1843) (dec_true fact1844) (dec_true fact1845) (dec_true fact1846)
    (dec_false fact1847) (dec_false fact1848) (dec_false fact1851) (dec_false fact1854) (dec_false
    fact1855) (dec_false fact1856) (dec_false fact1857) (dec_false fact1858) (dec_false fact1859)
    (dec_false fact1860) (dec_false fact1853) (dec_true fact1861) (dec_true fact1849) (dec_true
    fact1862) (dec_false fact1863) (dec_true fact1852) (dec_false fact1850) (dec_false fact1864)
    (dec_false fact1865) (dec_true fact1867) (dec_false fact1868) (dec_false fact1869)

/-- Existence of the indicated topological profile. -/
theorem existsRow877 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (146276607 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.StationaryGraph.SpaceTS) ⊕ (OnePoint (TopologyByExample.MADPsiSpace))),
    inferInstance, realises877⟩
-- 100000000011000000000000000101: wedge(khalimsky-line, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness909 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle))) := ⟨fact1870, fact1871,
    fact1872, fact1873, fact1874, fact1875, fact1876, fact1877, fact1878, fact1879, fact1880,
    fact1881, fact1882, fact1883, fact1884, fact1885, fact1887, fact1889, fact1886, fact1890,
    fact1891, fact1892, fact1893, fact1894, fact1895, fact1896, fact1897, fact1898, fact1899,
    fact1900⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises909 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.WarsawCircle)) = (fun i ↦ (671091713 :
    Nat).testBit i.val) :=
  Core.mk_realises 671091713 (dec_true fact1870) (dec_false fact1871) (dec_false fact1872)
    (dec_false fact1873) (dec_false fact1874) (dec_false fact1875) (dec_false fact1876) (dec_false
    fact1877) (dec_false fact1878) (dec_false fact1879) (dec_true fact1880) (dec_true fact1881)
    (dec_false fact1882) (dec_false fact1883) (dec_false fact1884) (dec_false fact1885) (dec_false
    fact1887) (dec_false fact1889) (dec_false fact1886) (dec_false fact1890) (dec_false fact1891)
    (dec_false fact1892) (dec_false fact1893) (dec_false fact1894) (dec_false fact1895) (dec_false
    fact1896) (dec_false fact1897) (dec_true fact1898) (dec_false fact1899) (dec_true fact1900)

/-- Existence of the indicated topological profile. -/
theorem existsRow909 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671091713 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.WarsawCircle)), inferInstance, realises909⟩
-- 100000011011100000000000000101: wedge(real-line, open-extension(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness926 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) := ⟨fact1901,
    fact1902, fact1903, fact1904, fact1905, fact1906, fact1907, fact1908, fact1909, fact1911,
    fact1912, fact1913, fact1914, fact1915, fact1916, fact1917, fact1919, fact1921, fact1918,
    fact1923, fact1925, fact1927, fact1929, fact1931, fact1933, fact1935, fact1937, fact1938,
    fact1939, fact1941⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises926 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) = (fun i ↦ (671096193 :
    Nat).testBit i.val) :=
  Core.mk_realises 671096193 (dec_true fact1901) (dec_false fact1902) (dec_false fact1903)
    (dec_false fact1904) (dec_false fact1905) (dec_false fact1906) (dec_false fact1907) (dec_true
    fact1908) (dec_true fact1909) (dec_false fact1911) (dec_true fact1912) (dec_true fact1913)
    (dec_true fact1914) (dec_false fact1915) (dec_false fact1916) (dec_false fact1917) (dec_false
    fact1919) (dec_false fact1921) (dec_false fact1918) (dec_false fact1923) (dec_false fact1925)
    (dec_false fact1927) (dec_false fact1929) (dec_false fact1931) (dec_false fact1933) (dec_false
    fact1935) (dec_false fact1937) (dec_true fact1938) (dec_false fact1939) (dec_true fact1941)

/-- Existence of the indicated topological profile. -/
theorem existsRow926 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096193 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))), inferInstance, realises926⟩
-- 110000000010000000110000000101: wedge(ultrafilter-cantor-chain, ultrafilter-cantor-chain)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1097 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCantorChain) (TopologyByExample.UltrafilterCantorChain))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCantorChain) (TopologyByExample.UltrafilterCantorChain)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain))) := ⟨fact1950, fact1951, fact1958, fact1960,
    fact1963, fact1965, fact1970, fact1971, fact1973, fact1975, fact1977, fact1980, fact1982,
    fact1985, fact1987, fact1990, fact1992, fact1993, fact1994, fact1995, fact1997, fact1999,
    fact2002, fact2004, fact2005, fact2008, fact2010, fact2012, fact2013, fact2014⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1097 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.UltrafilterCantorChain) (TopologyByExample.UltrafilterCantorChain)) = (fun i
    ↦ (671876099 : Nat).testBit i.val) :=
  Core.mk_realises 671876099 (dec_true fact1950) (dec_true fact1951) (dec_false fact1958)
    (dec_false fact1960) (dec_false fact1963) (dec_false fact1965) (dec_false fact1970) (dec_false
    fact1971) (dec_false fact1973) (dec_false fact1975) (dec_true fact1977) (dec_false fact1980)
    (dec_false fact1982) (dec_false fact1985) (dec_false fact1987) (dec_false fact1990) (dec_false
    fact1992) (dec_false fact1993) (dec_true fact1994) (dec_true fact1995) (dec_false fact1997)
    (dec_false fact1999) (dec_false fact2002) (dec_false fact2004) (dec_false fact2005) (dec_false
    fact2008) (dec_false fact2010) (dec_true fact2012) (dec_false fact2013) (dec_true fact2014)

/-- Existence of the indicated topological profile. -/
theorem existsRow1097 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671876099 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.UltrafilterCantorChain)
    (TopologyByExample.UltrafilterCantorChain)), inferInstance, realises1097⟩
-- 110000000010000010110000000101: ultrafilter-cantor-chain

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1099 : (T0Space TopologyByExample.UltrafilterCantorChain) ∧ (T1Space
    TopologyByExample.UltrafilterCantorChain) ∧ (¬(T2Space
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(T25Space
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(RegularSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(NormalSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (PreconnectedSpace
    TopologyByExample.UltrafilterCantorChain) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.UltrafilterCantorChain) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.UltrafilterCantorChain)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.UltrafilterCantorChain) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.UltrafilterCantorChain) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(DiscreteTopology
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.UltrafilterCantorChain) ∧ (¬(CompactSpace
    TopologyByExample.UltrafilterCantorChain)) ∧ (ParacompactSpace
    TopologyByExample.UltrafilterCantorChain) := ⟨fact1949, fact1946, fact1957, fact1959, fact1962,
    fact1964, fact1969, fact1956, fact1972, fact1974, fact1976, fact1979, fact1981, fact1984,
    fact1986, fact1989, fact1942, fact1943, fact1953, fact1978, fact1996, fact1998, fact2001,
    fact2003, fact1988, fact2007, fact2009, fact2011, fact1944, fact1952⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1099 : Core.studyRow (TopologyByExample.UltrafilterCantorChain) = (fun i ↦
    (671941635 : Nat).testBit i.val) :=
  Core.mk_realises 671941635 (dec_true fact1949) (dec_true fact1946) (dec_false fact1957)
    (dec_false fact1959) (dec_false fact1962) (dec_false fact1964) (dec_false fact1969) (dec_false
    fact1956) (dec_false fact1972) (dec_false fact1974) (dec_true fact1976) (dec_false fact1979)
    (dec_false fact1981) (dec_false fact1984) (dec_false fact1986) (dec_false fact1989) (dec_true
    fact1942) (dec_false fact1943) (dec_true fact1953) (dec_true fact1978) (dec_false fact1996)
    (dec_false fact1998) (dec_false fact2001) (dec_false fact2003) (dec_false fact1988) (dec_false
    fact2007) (dec_false fact2009) (dec_true fact2011) (dec_false fact1944) (dec_true fact1952)

/-- Existence of the indicated topological profile. -/
theorem existsRow1099 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671941635 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UltrafilterCantorChain), inferInstance, realises1099⟩
-- 110000000000000000011000000101: sum(rationals, two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1101 : (T0Space ((ℚ) ⊕ (TopologyByExample.TwoLimitSequence))) ∧ (T1Space ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℚ)
    ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyRegularSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PerfectlyNormalSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyPathConnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace ((ℚ)
    ⊕ (TopologyByExample.TwoLimitSequence))) ∧ (TotallyDisconnectedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(TotallySeparatedSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ZeroDimensionalSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(DiscreteTopology ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℚ)
    ⊕ (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(CompactSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence)))) ∧ (ParacompactSpace ((ℚ) ⊕
    (TopologyByExample.TwoLimitSequence))) := ⟨fact2015, fact2016, fact2017, fact2018, fact2019,
    fact2020, fact2021, fact2022, fact2023, fact2024, fact2025, fact2026, fact2027, fact2028,
    fact2029, fact2030, fact2031, fact2032, fact2033, fact2034, fact2035, fact2036, fact2037,
    fact2038, fact2039, fact2040, fact2041, fact2042, fact2043, fact2045⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1101 : Core.studyRow ((ℚ) ⊕ (TopologyByExample.TwoLimitSequence)) = (fun i ↦
    (672661507 : Nat).testBit i.val) :=
  Core.mk_realises 672661507 (dec_true fact2015) (dec_true fact2016) (dec_false fact2017)
    (dec_false fact2018) (dec_false fact2019) (dec_false fact2020) (dec_false fact2021) (dec_false
    fact2022) (dec_false fact2023) (dec_false fact2024) (dec_false fact2025) (dec_false fact2026)
    (dec_false fact2027) (dec_false fact2028) (dec_false fact2029) (dec_false fact2030) (dec_false
    fact2031) (dec_false fact2032) (dec_false fact2033) (dec_true fact2034) (dec_true fact2035)
    (dec_false fact2036) (dec_false fact2037) (dec_false fact2038) (dec_false fact2039) (dec_false
    fact2040) (dec_false fact2041) (dec_true fact2042) (dec_false fact2043) (dec_true fact2045)

/-- Existence of the indicated topological profile. -/
theorem existsRow1101 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (672661507 : Nat).testBit i.val) :=
  ⟨((ℚ) ⊕ (TopologyByExample.TwoLimitSequence)), inferInstance, realises1101⟩
-- 111111111111100000000000011101: wedge(real-line, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1152 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (T25Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.WarsawCircle))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.WarsawCircle)))) ∧ (TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle))) := ⟨fact2046,
    fact2047, fact2048, fact2049, fact2050, fact2051, fact2052, fact2053, fact2054, fact2055,
    fact2056, fact2057, fact2058, fact2059, fact2060, fact2061, fact2063, fact2064, fact2065,
    fact2062, fact2066, fact2067, fact2068, fact2069, fact2070, fact2071, fact2072, fact2073,
    fact2074, fact2075⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1152 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (771760127 : Nat).testBit i.val) :=
  Core.mk_realises 771760127 (dec_true fact2046) (dec_true fact2047) (dec_true fact2048) (dec_true
    fact2049) (dec_true fact2050) (dec_true fact2051) (dec_true fact2052) (dec_true fact2053)
    (dec_true fact2054) (dec_true fact2055) (dec_true fact2056) (dec_true fact2057) (dec_true
    fact2058) (dec_false fact2059) (dec_false fact2060) (dec_false fact2061) (dec_false fact2063)
    (dec_false fact2064) (dec_false fact2065) (dec_false fact2062) (dec_false fact2066) (dec_false
    fact2067) (dec_false fact2068) (dec_false fact2069) (dec_false fact2070) (dec_true fact2071)
    (dec_true fact2072) (dec_true fact2073) (dec_false fact2074) (dec_true fact2075)

/-- Existence of the indicated topological profile. -/
theorem existsRow1152 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (771760127 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.WarsawCircle)), inferInstance,
    realises1152⟩
-- 000000000000000000000000000111: indiscrete-loop-blowup(two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1163 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence))) := ⟨fact2077, fact2078, fact2082, fact2083, fact2084,
    fact2081, fact2085, fact2086, fact2087, fact2088, fact2089, fact2090, fact2092, fact2093,
    fact2094, fact2095, fact2096, fact2097, fact2098, fact2099, fact2100, fact2101, fact2102,
    fact2103, fact2104, fact2105, fact2106, fact2107, fact2108, fact2109⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1163 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (939524096 : Nat).testBit i.val) :=
  Core.mk_realises 939524096 (dec_false fact2077) (dec_false fact2078) (dec_false fact2082)
    (dec_false fact2083) (dec_false fact2084) (dec_false fact2081) (dec_false fact2085) (dec_false
    fact2086) (dec_false fact2087) (dec_false fact2088) (dec_false fact2089) (dec_false fact2090)
    (dec_false fact2092) (dec_false fact2093) (dec_false fact2094) (dec_false fact2095) (dec_false
    fact2096) (dec_false fact2097) (dec_false fact2098) (dec_false fact2099) (dec_false fact2100)
    (dec_false fact2101) (dec_false fact2102) (dec_false fact2103) (dec_false fact2104) (dec_false
    fact2105) (dec_false fact2106) (dec_true fact2107) (dec_true fact2108) (dec_true fact2109)

/-- Existence of the indicated topological profile. -/
theorem existsRow1163 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524096 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises1163⟩
-- 110000000000000000000000000111: sum(two-limit-sequence, uniform-cone(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1165 : (T0Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧ (T1Space
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T2Space ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace ((TopologyByExample.TwoLimitSequence)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (CompactSpace ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧ (ParacompactSpace
    ((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact2111, fact2113, fact2114, fact2115, fact2116,
    fact2117, fact2118, fact2119, fact2120, fact2121, fact2123, fact2124, fact2125, fact2126,
    fact2127, fact2128, fact2129, fact2135, fact2136, fact2134, fact2141, fact2142, fact2143,
    fact2145, fact2146, fact2147, fact2148, fact2150, fact2152, fact2154⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1165 : Core.studyRow ((TopologyByExample.TwoLimitSequence) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (939524099 :
    Nat).testBit i.val) :=
  Core.mk_realises 939524099 (dec_true fact2111) (dec_true fact2113) (dec_false fact2114)
    (dec_false fact2115) (dec_false fact2116) (dec_false fact2117) (dec_false fact2118) (dec_false
    fact2119) (dec_false fact2120) (dec_false fact2121) (dec_false fact2123) (dec_false fact2124)
    (dec_false fact2125) (dec_false fact2126) (dec_false fact2127) (dec_false fact2128) (dec_false
    fact2129) (dec_false fact2135) (dec_false fact2136) (dec_false fact2134) (dec_false fact2141)
    (dec_false fact2142) (dec_false fact2143) (dec_false fact2145) (dec_false fact2146) (dec_false
    fact2147) (dec_false fact2148) (dec_true fact2150) (dec_true fact2152) (dec_true fact2154)

/-- Existence of the indicated topological profile. -/
theorem existsRow1165 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524099 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.TwoLimitSequence) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))), inferInstance, realises1165⟩
-- 000000000010000000000000000111: indiscrete-loop-blowup(pathless-cone(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1176 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact2155, fact2156, fact2162, fact2163, fact2164,
    fact2161, fact2166, fact2169, fact2171, fact2173, fact2174, fact2175, fact2176, fact2177,
    fact2178, fact2179, fact2180, fact2181, fact2182, fact2183, fact2184, fact2185, fact2186,
    fact2187, fact2188, fact2189, fact2190, fact2191, fact2192, fact2194⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1176 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (939525120 :
    Nat).testBit i.val) :=
  Core.mk_realises 939525120 (dec_false fact2155) (dec_false fact2156) (dec_false fact2162)
    (dec_false fact2163) (dec_false fact2164) (dec_false fact2161) (dec_false fact2166) (dec_false
    fact2169) (dec_false fact2171) (dec_false fact2173) (dec_true fact2174) (dec_false fact2175)
    (dec_false fact2176) (dec_false fact2177) (dec_false fact2178) (dec_false fact2179) (dec_false
    fact2180) (dec_false fact2181) (dec_false fact2182) (dec_false fact2183) (dec_false fact2184)
    (dec_false fact2185) (dec_false fact2186) (dec_false fact2187) (dec_false fact2188) (dec_false
    fact2189) (dec_false fact2190) (dec_true fact2191) (dec_true fact2192) (dec_true fact2194)

/-- Existence of the indicated topological profile. -/
theorem existsRow1176 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525120 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))), inferInstance, realises1176⟩
-- 110000000011000000000000000111: wedge(telophase, alexandroff-square)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1191 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare))) := ⟨fact2195, fact2196, fact2198, fact2200, fact2202,
    fact2205, fact2207, fact2209, fact2210, fact2211, fact2212, fact2213, fact2214, fact2215,
    fact2216, fact2217, fact2219, fact2220, fact2221, fact2218, fact2222, fact2223, fact2224,
    fact2225, fact2226, fact2227, fact2228, fact2229, fact2230, fact2232⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1191 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.AlexandroffSquare)) = (fun i ↦ (939527171 :
    Nat).testBit i.val) :=
  Core.mk_realises 939527171 (dec_true fact2195) (dec_true fact2196) (dec_false fact2198)
    (dec_false fact2200) (dec_false fact2202) (dec_false fact2205) (dec_false fact2207) (dec_false
    fact2209) (dec_false fact2210) (dec_false fact2211) (dec_true fact2212) (dec_true fact2213)
    (dec_false fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217) (dec_false
    fact2219) (dec_false fact2220) (dec_false fact2221) (dec_false fact2218) (dec_false fact2222)
    (dec_false fact2223) (dec_false fact2224) (dec_false fact2225) (dec_false fact2226) (dec_false
    fact2227) (dec_false fact2228) (dec_true fact2229) (dec_true fact2230) (dec_true fact2232)

/-- Existence of the indicated topological profile. -/
theorem existsRow1191 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527171 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.AlexandroffSquare)), inferInstance, realises1191⟩
-- 000001111011000000000000000111: indiscrete-tail-blowup(wedge(long-circle, warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1197 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) := ⟨fact2234, fact2235, fact2239, fact2240, fact2241,
    fact2243, fact2245, fact2247, fact2249, fact2251, fact2253, fact2237, fact2238, fact2255,
    fact2257, fact2258, fact2259, fact2260, fact2261, fact2262, fact2263, fact2264, fact2265,
    fact2266, fact2267, fact2268, fact2269, fact2271, fact2273, fact2275⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1197 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (939527648 : Nat).testBit i.val) :=
  Core.mk_realises 939527648 (dec_false fact2234) (dec_false fact2235) (dec_false fact2239)
    (dec_false fact2240) (dec_false fact2241) (dec_true fact2243) (dec_true fact2245) (dec_true
    fact2247) (dec_true fact2249) (dec_false fact2251) (dec_true fact2253) (dec_true fact2237)
    (dec_false fact2238) (dec_false fact2255) (dec_false fact2257) (dec_false fact2258) (dec_false
    fact2259) (dec_false fact2260) (dec_false fact2261) (dec_false fact2262) (dec_false fact2263)
    (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_false fact2267) (dec_false
    fact2268) (dec_false fact2269) (dec_true fact2271) (dec_true fact2273) (dec_true fact2275)

/-- Existence of the indicated topological profile. -/
theorem existsRow1197 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527648 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))), inferInstance, realises1197⟩
-- 000001111111000000000000000111: indiscrete-tail-blowup(warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1198 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (NormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) := ⟨fact2276, fact2277, fact2279, fact2280, fact2281,
    Shared03.fact399, Shared03.fact381, Shared03.fact393, Shared03.fact376, fact2282,
    Shared03.fact384, Shared03.fact398, fact2278, Shared03.fact391, fact2283, fact2284, fact2285,
    fact2286, fact2287, fact2288, fact2289, fact2290, fact2291, fact2292, fact2293, fact2294,
    fact2295, Shared03.fact388, fact2296, Shared03.fact395⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1198 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939528160 : Nat).testBit i.val) :=
  Core.mk_realises 939528160 (dec_false fact2276) (dec_false fact2277) (dec_false fact2279)
    (dec_false fact2280) (dec_false fact2281) (dec_true Shared03.fact399) (dec_true
    Shared03.fact381) (dec_true Shared03.fact393) (dec_true Shared03.fact376) (dec_true fact2282)
    (dec_true Shared03.fact384) (dec_true Shared03.fact398) (dec_false fact2278) (dec_false
    Shared03.fact391) (dec_false fact2283) (dec_false fact2284) (dec_false fact2285) (dec_false
    fact2286) (dec_false fact2287) (dec_false fact2288) (dec_false fact2289) (dec_false fact2290)
    (dec_false fact2291) (dec_false fact2292) (dec_false fact2293) (dec_false fact2294) (dec_false
    fact2295) (dec_true Shared03.fact388) (dec_true fact2296) (dec_true Shared03.fact395)

/-- Existence of the indicated topological profile. -/
theorem existsRow1198 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939528160 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)), inferInstance,
    realises1198⟩
-- 000000000011100000000000000111: indiscrete-loop-blowup(uniform-cone(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1199 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact2298, fact2299, fact2304, fact2305, fact2306,
    fact2303, fact2308, fact2310, fact2312, fact2314, fact2315, fact2316, fact2318, fact2320,
    fact2322, fact2323, fact2324, fact2325, fact2326, fact2327, fact2328, fact2329, fact2330,
    fact2331, fact2332, fact2333, fact2334, fact2335, fact2336, fact2337⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1199 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (939531264 :
    Nat).testBit i.val) :=
  Core.mk_realises 939531264 (dec_false fact2298) (dec_false fact2299) (dec_false fact2304)
    (dec_false fact2305) (dec_false fact2306) (dec_false fact2303) (dec_false fact2308) (dec_false
    fact2310) (dec_false fact2312) (dec_false fact2314) (dec_true fact2315) (dec_true fact2316)
    (dec_true fact2318) (dec_false fact2320) (dec_false fact2322) (dec_false fact2323) (dec_false
    fact2324) (dec_false fact2325) (dec_false fact2326) (dec_false fact2327) (dec_false fact2328)
    (dec_false fact2329) (dec_false fact2330) (dec_false fact2331) (dec_false fact2332) (dec_false
    fact2333) (dec_false fact2334) (dec_true fact2335) (dec_true fact2336) (dec_true fact2337)

/-- Existence of the indicated topological profile. -/
theorem existsRow1199 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531264 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))), inferInstance, realises1199⟩
-- 110000000011100000000000000111: uniform-cone(two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1201 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))) ∧ (T1Space (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))
    ∧ (PreconnectedSpace (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))))
    ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence))) := ⟨fact2110, fact2112,
    fact2338, fact2339, fact2340, fact2302, fact2307, fact2309, fact2311, fact2313, fact2137,
    fact2130, fact2317, fact2319, fact2321, fact2341, fact2131, fact2342, fact2343, fact2133,
    fact2140, fact2344, fact2345, fact2144, fact2139, fact2138, fact2346, fact2149, fact2151,
    fact2153⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1201 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.TwoLimitSequence)) = (fun i ↦ (939531267 : Nat).testBit i.val) :=
  Core.mk_realises 939531267 (dec_true fact2110) (dec_true fact2112) (dec_false fact2338)
    (dec_false fact2339) (dec_false fact2340) (dec_false fact2302) (dec_false fact2307) (dec_false
    fact2309) (dec_false fact2311) (dec_false fact2313) (dec_true fact2137) (dec_true fact2130)
    (dec_true fact2317) (dec_false fact2319) (dec_false fact2321) (dec_false fact2341) (dec_false
    fact2131) (dec_false fact2342) (dec_false fact2343) (dec_false fact2133) (dec_false fact2140)
    (dec_false fact2344) (dec_false fact2345) (dec_false fact2144) (dec_false fact2139) (dec_false
    fact2138) (dec_false fact2346) (dec_true fact2149) (dec_true fact2151) (dec_true fact2153)

/-- Existence of the indicated topological profile. -/
theorem existsRow1201 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531267 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.TwoLimitSequence)), inferInstance,
    realises1201⟩
-- 000000011011100000000000000111: indiscrete-loop-blowup(open-extension(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1206 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) := ⟨fact2347, fact2348, fact2352, fact2353, fact2354,
    fact2351, fact2355, fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362,
    fact2363, fact2364, fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371,
    fact2372, fact2373, fact2374, fact2375, fact2376, fact2378, fact2379⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1206 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) = (fun i ↦ (939531648 :
    Nat).testBit i.val) :=
  Core.mk_realises 939531648 (dec_false fact2347) (dec_false fact2348) (dec_false fact2352)
    (dec_false fact2353) (dec_false fact2354) (dec_false fact2351) (dec_false fact2355) (dec_true
    fact2356) (dec_true fact2357) (dec_false fact2358) (dec_true fact2359) (dec_true fact2360)
    (dec_true fact2361) (dec_false fact2362) (dec_false fact2363) (dec_false fact2364) (dec_false
    fact2365) (dec_false fact2366) (dec_false fact2367) (dec_false fact2368) (dec_false fact2369)
    (dec_false fact2370) (dec_false fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false
    fact2374) (dec_false fact2375) (dec_true fact2376) (dec_true fact2378) (dec_true fact2379)

/-- Existence of the indicated topological profile. -/
theorem existsRow1206 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531648 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))), inferInstance, realises1206⟩
-- 100000011011100000000000000111: wedge(warsaw-circle, open-extension(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1207 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) := ⟨fact2380, fact2381,
    fact2382, fact2383, fact2384, fact2385, fact2386, fact2387, fact2388, fact2389, fact2390,
    fact2391, fact2392, fact2393, fact2394, fact2395, fact2397, fact2399, fact2396, fact2400,
    fact2401, fact2402, fact2403, fact2404, fact2405, fact2406, fact2407, fact2408, fact2409,
    fact2410⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1207 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.WarsawCircle) (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (939531649 : Nat).testBit i.val) :=
  Core.mk_realises 939531649 (dec_true fact2380) (dec_false fact2381) (dec_false fact2382)
    (dec_false fact2383) (dec_false fact2384) (dec_false fact2385) (dec_false fact2386) (dec_true
    fact2387) (dec_true fact2388) (dec_false fact2389) (dec_true fact2390) (dec_true fact2391)
    (dec_true fact2392) (dec_false fact2393) (dec_false fact2394) (dec_false fact2395) (dec_false
    fact2397) (dec_false fact2399) (dec_false fact2396) (dec_false fact2400) (dec_false fact2401)
    (dec_false fact2402) (dec_false fact2403) (dec_false fact2404) (dec_false fact2405) (dec_false
    fact2406) (dec_false fact2407) (dec_true fact2408) (dec_true fact2409) (dec_true fact2410)

/-- Existence of the indicated topological profile. -/
theorem existsRow1207 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531649 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.WarsawCircle)
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))), inferInstance,
    realises1207⟩
-- 000001111011100000000000000111: indiscrete-loop-blowup(wedge(long-circle, warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1208 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) := ⟨fact2411, fact2412, fact2413, fact2414, fact2415,
    fact2416, fact2417, fact2418, fact2419, fact2420, fact2421, fact2422, fact2424, fact2425,
    fact2426, fact2427, fact2428, fact2429, fact2430, fact2431, fact2432, fact2433, fact2434,
    fact2435, fact2436, fact2437, fact2438, fact2439, fact2440, fact2441⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1208 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (939531744 : Nat).testBit i.val) :=
  Core.mk_realises 939531744 (dec_false fact2411) (dec_false fact2412) (dec_false fact2413)
    (dec_false fact2414) (dec_false fact2415) (dec_true fact2416) (dec_true fact2417) (dec_true
    fact2418) (dec_true fact2419) (dec_false fact2420) (dec_true fact2421) (dec_true fact2422)
    (dec_true fact2424) (dec_false fact2425) (dec_false fact2426) (dec_false fact2427) (dec_false
    fact2428) (dec_false fact2429) (dec_false fact2430) (dec_false fact2431) (dec_false fact2432)
    (dec_false fact2433) (dec_false fact2434) (dec_false fact2435) (dec_false fact2436) (dec_false
    fact2437) (dec_false fact2438) (dec_true fact2439) (dec_true fact2440) (dec_true fact2441)

/-- Existence of the indicated topological profile. -/
theorem existsRow1208 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531744 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))), inferInstance, realises1208⟩
-- 111111111011100000000000000111: wedge(long-circle, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1209 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle))) := ⟨fact2442,
    fact2443, fact2444, fact2445, fact2446, fact2242, fact2244, fact2246, fact2248, fact2250,
    fact2252, fact2236, fact2423, fact2254, fact2256, fact2447, fact2449, fact2450, fact2451,
    fact2452, fact2453, fact2454, fact2455, fact2456, fact2457, fact2458, fact2459, fact2270,
    fact2272, fact2274⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1209 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.WarsawCircle)) = (fun i ↦ (939531775 :
    Nat).testBit i.val) :=
  Core.mk_realises 939531775 (dec_true fact2442) (dec_true fact2443) (dec_true fact2444) (dec_true
    fact2445) (dec_true fact2446) (dec_true fact2242) (dec_true fact2244) (dec_true fact2246)
    (dec_true fact2248) (dec_false fact2250) (dec_true fact2252) (dec_true fact2236) (dec_true
    fact2423) (dec_false fact2254) (dec_false fact2256) (dec_false fact2447) (dec_false fact2449)
    (dec_false fact2450) (dec_false fact2451) (dec_false fact2452) (dec_false fact2453) (dec_false
    fact2454) (dec_false fact2455) (dec_false fact2456) (dec_false fact2457) (dec_false fact2458)
    (dec_false fact2459) (dec_true fact2270) (dec_true fact2272) (dec_true fact2274)

/-- Existence of the indicated topological profile. -/
theorem existsRow1209 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939531775 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.WarsawCircle)), inferInstance, realises1209⟩
-- 000001111111100000000000000111: indiscrete-loop-blowup(warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1210 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))) ∧
    (PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))
    ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) := ⟨Shared00.fact412, Shared00.fact413, Shared00.fact414,
    Shared00.fact415, Shared00.fact416, Shared00.fact424, Shared00.fact404, Shared00.fact421,
    Shared00.fact400, fact2460, Shared00.fact407, fact2461, fact2462, Shared00.fact419, fact2463,
    fact2464, Shared00.fact395, Shared00.fact417, fact2465, fact2466, fact2467, fact2468, fact2469,
    fact2470, fact2471, fact2472, fact2473, Shared00.fact411, Shared00.fact397, Shared00.fact423⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1210 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939532256 : Nat).testBit i.val) :=
  Core.mk_realises 939532256 (dec_false Shared00.fact412) (dec_false Shared00.fact413) (dec_false
    Shared00.fact414) (dec_false Shared00.fact415) (dec_false Shared00.fact416) (dec_true
    Shared00.fact424) (dec_true Shared00.fact404) (dec_true Shared00.fact421) (dec_true
    Shared00.fact400) (dec_true fact2460) (dec_true Shared00.fact407) (dec_true fact2461) (dec_true
    fact2462) (dec_false Shared00.fact419) (dec_false fact2463) (dec_false fact2464) (dec_false
    Shared00.fact395) (dec_false Shared00.fact417) (dec_false fact2465) (dec_false fact2466)
    (dec_false fact2467) (dec_false fact2468) (dec_false fact2469) (dec_false fact2470) (dec_false
    fact2471) (dec_false fact2472) (dec_false fact2473) (dec_true Shared00.fact411) (dec_true
    Shared00.fact397) (dec_true Shared00.fact423)

/-- Existence of the indicated topological profile. -/
theorem existsRow1210 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532256 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)), inferInstance,
    realises1210⟩
-- 110000000011011000000000000111: wedge(opc-hewitt-star-doubled-circle, telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1266 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.Telophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.Telophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.Telophase))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase))) := ⟨fact2474,
    fact2475, fact2476, fact2477, fact2478, fact2479, fact2480, fact2481, fact2482, fact2483,
    fact2484, fact2485, fact2486, fact2487, fact2488, fact2489, fact2491, fact2492, fact2493,
    fact2494, fact2495, fact2496, fact2497, fact2498, fact2499, fact2500, fact2501, fact2502,
    fact2503, fact2504⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1266 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.Telophase)) = (fun i ↦
    (939551747 : Nat).testBit i.val) :=
  Core.mk_realises 939551747 (dec_true fact2474) (dec_true fact2475) (dec_false fact2476)
    (dec_false fact2477) (dec_false fact2478) (dec_false fact2479) (dec_false fact2480) (dec_false
    fact2481) (dec_false fact2482) (dec_false fact2483) (dec_true fact2484) (dec_true fact2485)
    (dec_false fact2486) (dec_true fact2487) (dec_true fact2488) (dec_false fact2489) (dec_false
    fact2491) (dec_false fact2492) (dec_false fact2493) (dec_false fact2494) (dec_false fact2495)
    (dec_false fact2496) (dec_false fact2497) (dec_false fact2498) (dec_false fact2499) (dec_false
    fact2500) (dec_false fact2501) (dec_true fact2502) (dec_true fact2503) (dec_true fact2504)

/-- Existence of the indicated topological profile. -/
theorem existsRow1266 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551747 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.Telophase)), inferInstance, realises1266⟩
-- 000001111111011000000000000111: indiscrete-tail-blowup(unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1273 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (RegularSpace (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (unitInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (unitInterval))) ∧ (CompactSpace (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp (unitInterval))) := ⟨fact2505,
    fact2506, fact2509, fact2510, fact2511, fact2512, fact2513, fact2514, fact2515, fact2516,
    fact2517, fact2507, fact2508, fact2518, fact2519, fact2520, fact2521, fact2522, fact2523,
    fact2524, fact2525, fact2526, fact2527, fact2528, fact2529, fact2530, fact2531, fact2532,
    fact2533, fact2534⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1273 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp (unitInterval)) =
    (fun i ↦ (939552736 : Nat).testBit i.val) :=
  Core.mk_realises 939552736 (dec_false fact2505) (dec_false fact2506) (dec_false fact2509)
    (dec_false fact2510) (dec_false fact2511) (dec_true fact2512) (dec_true fact2513) (dec_true
    fact2514) (dec_true fact2515) (dec_true fact2516) (dec_true fact2517) (dec_true fact2507)
    (dec_false fact2508) (dec_true fact2518) (dec_true fact2519) (dec_false fact2520) (dec_false
    fact2521) (dec_false fact2522) (dec_false fact2523) (dec_false fact2524) (dec_false fact2525)
    (dec_false fact2526) (dec_false fact2527) (dec_false fact2528) (dec_false fact2529) (dec_false
    fact2530) (dec_false fact2531) (dec_true fact2532) (dec_true fact2533) (dec_true fact2534)

/-- Existence of the indicated topological profile. -/
theorem existsRow1273 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939552736 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (unitInterval)), inferInstance, realises1273⟩
-- 000001111111111000000000000111: indiscrete-loop-blowup(unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1283 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))) ∧ (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))) ∧ (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))
    ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) := ⟨fact2535,
    fact2536, fact2539, fact2540, fact2541, fact2542, fact2543, fact2544, fact2545, fact2546,
    fact2547, fact2548, fact2549, fact2550, fact2537, fact2538, fact2551, fact2552, fact2553,
    fact2554, fact2555, fact2556, fact2557, fact2558, fact2559, fact2560, fact2561, fact2562,
    fact2563, fact2564⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1283 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)) =
    (fun i ↦ (939556832 : Nat).testBit i.val) :=
  Core.mk_realises 939556832 (dec_false fact2535) (dec_false fact2536) (dec_false fact2539)
    (dec_false fact2540) (dec_false fact2541) (dec_true fact2542) (dec_true fact2543) (dec_true
    fact2544) (dec_true fact2545) (dec_true fact2546) (dec_true fact2547) (dec_true fact2548)
    (dec_true fact2549) (dec_true fact2550) (dec_true fact2537) (dec_false fact2538) (dec_false
    fact2551) (dec_false fact2552) (dec_false fact2553) (dec_false fact2554) (dec_false fact2555)
    (dec_false fact2556) (dec_false fact2557) (dec_false fact2558) (dec_false fact2559) (dec_false
    fact2560) (dec_false fact2561) (dec_true fact2562) (dec_true fact2563) (dec_true fact2564)

/-- Existence of the indicated topological profile. -/
theorem existsRow1283 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939556832 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (unitInterval)), inferInstance, realises1283⟩
-- 000000000011011100000000000111: wedge(telophase, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1296 : (¬(T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) := ⟨fact2565, fact2566, fact2567,
    fact2568, fact2569, fact2570, fact2571, fact2572, fact2574, fact2575, fact2576, fact2577,
    fact2578, fact2579, fact2580, fact2581, fact2582, fact2584, fact2583, fact2585, fact2586,
    fact2587, fact2588, fact2589, fact2590, fact2591, fact2592, fact2593, fact2594, fact2595⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1296 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Telophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))) =
    (fun i ↦ (939584512 : Nat).testBit i.val) :=
  Core.mk_realises 939584512 (dec_false fact2565) (dec_false fact2566) (dec_false fact2567)
    (dec_false fact2568) (dec_false fact2569) (dec_false fact2570) (dec_false fact2571) (dec_false
    fact2572) (dec_false fact2574) (dec_false fact2575) (dec_true fact2576) (dec_true fact2577)
    (dec_false fact2578) (dec_true fact2579) (dec_true fact2580) (dec_true fact2581) (dec_false
    fact2582) (dec_false fact2584) (dec_false fact2583) (dec_false fact2585) (dec_false fact2586)
    (dec_false fact2587) (dec_false fact2588) (dec_false fact2589) (dec_false fact2590) (dec_false
    fact2591) (dec_false fact2592) (dec_true fact2593) (dec_true fact2594) (dec_true fact2595)

/-- Existence of the indicated topological profile. -/
theorem existsRow1296 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939584512 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Telophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1296⟩
-- 100000000011011100000000000111: wedge(overlapping-interval, telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1297 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase))) := ⟨fact2596, fact2597, fact2598, fact2599, fact2600, fact2601,
    fact2602, fact2603, fact2604, fact2605, fact2606, fact2607, fact2608, fact2609, fact2610,
    fact2611, fact2613, fact2614, fact2612, fact2615, fact2616, fact2617, fact2618, fact2619,
    fact2620, fact2621, fact2622, fact2623, fact2624, fact2625⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1297 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.Telophase)) = (fun i ↦ (939584513 :
    Nat).testBit i.val) :=
  Core.mk_realises 939584513 (dec_true fact2596) (dec_false fact2597) (dec_false fact2598)
    (dec_false fact2599) (dec_false fact2600) (dec_false fact2601) (dec_false fact2602) (dec_false
    fact2603) (dec_false fact2604) (dec_false fact2605) (dec_true fact2606) (dec_true fact2607)
    (dec_false fact2608) (dec_true fact2609) (dec_true fact2610) (dec_true fact2611) (dec_false
    fact2613) (dec_false fact2614) (dec_false fact2612) (dec_false fact2615) (dec_false fact2616)
    (dec_false fact2617) (dec_false fact2618) (dec_false fact2619) (dec_false fact2620) (dec_false
    fact2621) (dec_false fact2622) (dec_true fact2623) (dec_true fact2624) (dec_true fact2625)

/-- Existence of the indicated topological profile. -/
theorem existsRow1297 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939584513 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.Telophase)), inferInstance, realises1297⟩
-- 110000000011011100000000000111: telophase

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1298 : (T0Space TopologyByExample.Telophase) ∧ (T1Space
    TopologyByExample.Telophase) ∧ (¬(T2Space TopologyByExample.Telophase)) ∧ (¬(T25Space
    TopologyByExample.Telophase)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Telophase)) ∧ (¬(RegularSpace TopologyByExample.Telophase)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.Telophase)) ∧ (¬(NormalSpace
    TopologyByExample.Telophase)) ∧ (¬(CompletelyNormalSpace TopologyByExample.Telophase)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Telophase)) ∧ (PreconnectedSpace
    TopologyByExample.Telophase) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Telophase) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Telophase)) ∧ (LocallyConnectedSpace TopologyByExample.Telophase) ∧
    (LocallyPathConnectedSpace TopologyByExample.Telophase) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Telophase) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Telophase)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Telophase)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Telophase)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Telophase)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Telophase)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Telophase)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Telophase)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.Telophase)) ∧ (¬(DiscreteTopology
    TopologyByExample.Telophase)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Telophase)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Telophase)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Telophase) ∧ (CompactSpace TopologyByExample.Telophase) ∧ (ParacompactSpace
    TopologyByExample.Telophase) := ⟨fact1158, fact1155, fact2197, fact2199, fact2201, fact2204,
    fact2206, fact2208, fact2573, fact2626, fact1170, fact1169, fact1173, fact1177, fact1176,
    fact1175, fact1182, fact1183, fact1181, fact2628, fact2629, fact2630, fact2633, fact2634,
    fact2635, fact2636, fact2637, fact1199, fact1196, fact2231⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1298 : Core.studyRow (TopologyByExample.Telophase) = (fun i ↦ (939584515 :
    Nat).testBit i.val) :=
  Core.mk_realises 939584515 (dec_true fact1158) (dec_true fact1155) (dec_false fact2197)
    (dec_false fact2199) (dec_false fact2201) (dec_false fact2204) (dec_false fact2206) (dec_false
    fact2208) (dec_false fact2573) (dec_false fact2626) (dec_true fact1170) (dec_true fact1169)
    (dec_false fact1173) (dec_true fact1177) (dec_true fact1176) (dec_true fact1175) (dec_false
    fact1182) (dec_false fact1183) (dec_false fact1181) (dec_false fact2628) (dec_false fact2629)
    (dec_false fact2630) (dec_false fact2633) (dec_false fact2634) (dec_false fact2635) (dec_false
    fact2636) (dec_false fact2637) (dec_true fact1199) (dec_true fact1196) (dec_true fact2231)

/-- Existence of the indicated topological profile. -/
theorem existsRow1298 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939584515 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Telophase), inferInstance, realises1298⟩
-- 000000011011100000100000000111: open-extension(indiscrete-loop-blowup(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1327 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (PreconnectedSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) := ⟨fact2638, fact2640, fact2641, fact2642, fact2643,
    fact2644, fact2645, fact2646, fact2647, fact2648, fact2649, fact2650, fact2651, fact2652,
    fact2653, fact2654, fact2655, fact2656, fact2657, fact2658, fact2659, fact2660, fact2661,
    fact2662, fact2663, fact2664, fact2665, fact2667, fact2668, fact2669⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1327 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))) = (fun i ↦
    (939793792 : Nat).testBit i.val) :=
  Core.mk_realises 939793792 (dec_false fact2638) (dec_false fact2640) (dec_false fact2641)
    (dec_false fact2642) (dec_false fact2643) (dec_false fact2644) (dec_false fact2645) (dec_true
    fact2646) (dec_true fact2647) (dec_false fact2648) (dec_true fact2649) (dec_true fact2650)
    (dec_true fact2651) (dec_false fact2652) (dec_false fact2653) (dec_false fact2654) (dec_false
    fact2655) (dec_false fact2656) (dec_true fact2657) (dec_false fact2658) (dec_false fact2659)
    (dec_false fact2660) (dec_false fact2661) (dec_false fact2662) (dec_false fact2663) (dec_false
    fact2664) (dec_false fact2665) (dec_true fact2667) (dec_true fact2668) (dec_true fact2669)

/-- Existence of the indicated topological profile. -/
theorem existsRow1327 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793792 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))), inferInstance, realises1327⟩
-- 100000011011100000100000000111: open-extension(warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1328 : (T0Space (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))
    ∧ (¬(T1Space (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) ∧ (CompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle))) := ⟨Shared01.fact728, fact1067, fact1069, fact1071,
    fact1073, fact1075, fact1077, Shared01.fact723, Shared01.fact713, fact1910, Shared01.fact714,
    Shared01.fact724, Shared01.fact708, Shared01.fact722, fact1086, fact1088, fact2670,
    Shared01.fact721, fact2671, fact1922, fact1924, fact1926, fact1928, fact1930, fact1932,
    fact1934, fact1936, fact1103, fact2377, fact1940⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1328 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939793793 : Nat).testBit i.val) :=
  Core.mk_realises 939793793 (dec_true Shared01.fact728) (dec_false fact1067) (dec_false fact1069)
    (dec_false fact1071) (dec_false fact1073) (dec_false fact1075) (dec_false fact1077) (dec_true
    Shared01.fact723) (dec_true Shared01.fact713) (dec_false fact1910) (dec_true Shared01.fact714)
    (dec_true Shared01.fact724) (dec_true Shared01.fact708) (dec_false Shared01.fact722) (dec_false
    fact1086) (dec_false fact1088) (dec_false fact2670) (dec_false Shared01.fact721) (dec_true
    fact2671) (dec_false fact1922) (dec_false fact1924) (dec_false fact1926) (dec_false fact1928)
    (dec_false fact1930) (dec_false fact1932) (dec_false fact1934) (dec_false fact1936) (dec_true
    fact1103) (dec_true fact2377) (dec_true fact1940)

/-- Existence of the indicated topological profile. -/
theorem existsRow1328 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793793 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.WarsawCircle)), inferInstance, realises1328⟩
-- 100000000011011000100000000111: closed-extension(unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1347 : (T0Space (TopologyByExample.ClosedExtension (unitInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension (unitInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedExtension (unitInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension (unitInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension
    (unitInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧ (CompactSpace
    (TopologyByExample.ClosedExtension (unitInterval))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedExtension (unitInterval))) := ⟨fact2672, fact2673, fact2674, fact2675,
    fact2676, fact2677, fact2678, fact2683, fact2687, fact2688, fact2690, fact2689, fact2691,
    fact2693, fact2692, fact2694, fact2695, fact2696, fact2680, fact2697, fact2698, fact2699,
    fact2700, fact2701, fact2702, fact2703, fact2704, fact2707, fact2708, fact2709⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1347 : Core.studyRow (TopologyByExample.ClosedExtension (unitInterval)) = (fun i ↦
    (939813889 : Nat).testBit i.val) :=
  Core.mk_realises 939813889 (dec_true fact2672) (dec_false fact2673) (dec_false fact2674)
    (dec_false fact2675) (dec_false fact2676) (dec_false fact2677) (dec_false fact2678) (dec_false
    fact2683) (dec_false fact2687) (dec_false fact2688) (dec_true fact2690) (dec_true fact2689)
    (dec_false fact2691) (dec_true fact2693) (dec_true fact2692) (dec_false fact2694) (dec_false
    fact2695) (dec_false fact2696) (dec_true fact2680) (dec_false fact2697) (dec_false fact2698)
    (dec_false fact2699) (dec_false fact2700) (dec_false fact2701) (dec_false fact2702) (dec_false
    fact2703) (dec_false fact2704) (dec_true fact2707) (dec_true fact2708) (dec_true fact2709)

/-- Existence of the indicated topological profile. -/
theorem existsRow1347 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939813889 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (unitInterval)), inferInstance, realises1347⟩
-- 000000011011111000100000000111: open-extension(indiscrete-loop-blowup(unit-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1358 : (¬(T0Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(T2Space (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval))))) ∧ (¬(T25Space (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (¬(RegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (CompletelyNormalSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval)))) ∧
    (ParacompactSpace (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (unitInterval)))) := ⟨fact2710, fact2712, fact2713, fact2714, fact2715, fact2716, fact2717,
    fact2718, fact2719, fact2720, fact2721, fact2722, fact2723, fact2724, fact2725, fact2726,
    fact2727, fact2728, fact2729, fact2730, fact2731, fact2732, fact2733, fact2734, fact2735,
    fact2736, fact2737, fact2739, fact2740, fact2741⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1358 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))) = (fun i ↦ (939818368 : Nat).testBit
    i.val) :=
  Core.mk_realises 939818368 (dec_false fact2710) (dec_false fact2712) (dec_false fact2713)
    (dec_false fact2714) (dec_false fact2715) (dec_false fact2716) (dec_false fact2717) (dec_true
    fact2718) (dec_true fact2719) (dec_false fact2720) (dec_true fact2721) (dec_true fact2722)
    (dec_true fact2723) (dec_true fact2724) (dec_true fact2725) (dec_false fact2726) (dec_false
    fact2727) (dec_false fact2728) (dec_true fact2729) (dec_false fact2730) (dec_false fact2731)
    (dec_false fact2732) (dec_false fact2733) (dec_false fact2734) (dec_false fact2735) (dec_false
    fact2736) (dec_false fact2737) (dec_true fact2739) (dec_true fact2740) (dec_true fact2741)

/-- Existence of the indicated topological profile. -/
theorem existsRow1358 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939818368 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp (unitInterval))),
    inferInstance, realises1358⟩
-- 100000011011111100100000000111: open-extension(unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1369 : (T0Space (TopologyByExample.OpenExtension (unitInterval))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (unitInterval)))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (unitInterval)))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (unitInterval)))) ∧ (¬(RegularSpace (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.OpenExtension (unitInterval)))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (CompletelyNormalSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (unitInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (unitInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (unitInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (unitInterval)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension
    (unitInterval)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.OpenExtension (unitInterval))))
    ∧ (¬(ZeroDimensionalSpace (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(DiscreteTopology (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension (unitInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (unitInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (CompactSpace
    (TopologyByExample.OpenExtension (unitInterval))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (unitInterval))) := ⟨fact2742, fact2743, fact2744, fact2745,
    fact2746, fact2747, fact2748, fact2749, fact2750, fact2751, fact2752, fact2753, fact2754,
    fact2755, fact2756, fact2757, fact2758, fact2759, fact2760, fact2761, fact2762, fact2763,
    fact2764, fact2765, fact2766, fact2767, fact2768, fact2770, fact2771, fact2772⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1369 : Core.studyRow (TopologyByExample.OpenExtension (unitInterval)) = (fun i ↦
    (939851137 : Nat).testBit i.val) :=
  Core.mk_realises 939851137 (dec_true fact2742) (dec_false fact2743) (dec_false fact2744)
    (dec_false fact2745) (dec_false fact2746) (dec_false fact2747) (dec_false fact2748) (dec_true
    fact2749) (dec_true fact2750) (dec_false fact2751) (dec_true fact2752) (dec_true fact2753)
    (dec_true fact2754) (dec_true fact2755) (dec_true fact2756) (dec_true fact2757) (dec_false
    fact2758) (dec_false fact2759) (dec_true fact2760) (dec_false fact2761) (dec_false fact2762)
    (dec_false fact2763) (dec_false fact2764) (dec_false fact2765) (dec_false fact2766) (dec_false
    fact2767) (dec_false fact2768) (dec_true fact2770) (dec_true fact2771) (dec_true fact2772)

/-- Existence of the indicated topological profile. -/
theorem existsRow1369 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939851137 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (unitInterval)), inferInstance, realises1369⟩
-- 110000000000000000010000000111: wedge(two-limit-sequence, pathless-cone(two-limit-sequence))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1375 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence)))) := ⟨fact2773, fact2774, fact2775, fact2776, fact2777,
    fact2778, fact2779, fact2780, fact2781, fact2782, fact2783, fact2784, fact2785, fact2786,
    fact2787, fact2788, fact2789, fact2790, fact2791, fact2792, fact2794, fact2796, fact2798,
    fact2800, fact2801, fact2803, fact2805, fact2806, fact2807, fact2808⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1375 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.TwoLimitSequence) (TopologyByExample.PathlessCone
    (TopologyByExample.TwoLimitSequence))) = (fun i ↦ (940048387 : Nat).testBit i.val) :=
  Core.mk_realises 940048387 (dec_true fact2773) (dec_true fact2774) (dec_false fact2775)
    (dec_false fact2776) (dec_false fact2777) (dec_false fact2778) (dec_false fact2779) (dec_false
    fact2780) (dec_false fact2781) (dec_false fact2782) (dec_false fact2783) (dec_false fact2784)
    (dec_false fact2785) (dec_false fact2786) (dec_false fact2787) (dec_false fact2788) (dec_false
    fact2789) (dec_false fact2790) (dec_false fact2791) (dec_true fact2792) (dec_false fact2794)
    (dec_false fact2796) (dec_false fact2798) (dec_false fact2800) (dec_false fact2801) (dec_false
    fact2803) (dec_false fact2805) (dec_true fact2806) (dec_true fact2807) (dec_true fact2808)

/-- Existence of the indicated topological profile. -/
theorem existsRow1375 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940048387 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.TwoLimitSequence)
    (TopologyByExample.PathlessCone (TopologyByExample.TwoLimitSequence))), inferInstance,
    realises1375⟩
-- 110000000000000000011000000111: countable-power(two-limit-sequence)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1396 : (T0Space (ℕ → (TopologyByExample.TwoLimitSequence))) ∧ (T1Space (ℕ →
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(T2Space (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(T25Space (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(RegularSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyRegularSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(NormalSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(CompletelyNormalSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PerfectlyNormalSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(PreconnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyConnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(LocallyPathConnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence))) ∧ (TotallyDisconnectedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence))) ∧ (¬(TotallySeparatedSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(ZeroDimensionalSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(DiscreteTopology (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℕ →
    (TopologyByExample.TwoLimitSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace (ℕ →
    (TopologyByExample.TwoLimitSequence))) ∧ (CompactSpace (ℕ →
    (TopologyByExample.TwoLimitSequence))) ∧ (ParacompactSpace (ℕ →
    (TopologyByExample.TwoLimitSequence))) := ⟨fact1685, fact1687, fact1689, fact1691, fact1693,
    fact1695, fact1697, fact1699, fact1702, fact1705, fact2809, fact2810, fact2811, fact1716,
    fact1719, fact1721, fact2812, fact2813, fact1726, fact1728, fact1707, fact1730, fact1732,
    fact1734, fact1710, fact1737, fact1740, fact1745, fact1742, fact2814⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1396 : Core.studyRow (ℕ → (TopologyByExample.TwoLimitSequence)) = (fun i ↦
    (941096963 : Nat).testBit i.val) :=
  Core.mk_realises 941096963 (dec_true fact1685) (dec_true fact1687) (dec_false fact1689)
    (dec_false fact1691) (dec_false fact1693) (dec_false fact1695) (dec_false fact1697) (dec_false
    fact1699) (dec_false fact1702) (dec_false fact1705) (dec_false fact2809) (dec_false fact2810)
    (dec_false fact2811) (dec_false fact1716) (dec_false fact1719) (dec_false fact1721) (dec_false
    fact2812) (dec_false fact2813) (dec_false fact1726) (dec_true fact1728) (dec_true fact1707)
    (dec_false fact1730) (dec_false fact1732) (dec_false fact1734) (dec_false fact1710) (dec_false
    fact1737) (dec_false fact1740) (dec_true fact1745) (dec_true fact1742) (dec_true fact2814)

/-- Existence of the indicated topological profile. -/
theorem existsRow1396 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (941096963 : Nat).testBit i.val) :=
  ⟨(ℕ → (TopologyByExample.TwoLimitSequence)), inferInstance, realises1396⟩
-- 110000000000000000011001000111: two-limit-sequence

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1433 : (T0Space TopologyByExample.TwoLimitSequence) ∧ (T1Space
    TopologyByExample.TwoLimitSequence) ∧ (¬(T2Space TopologyByExample.TwoLimitSequence)) ∧
    (¬(T25Space TopologyByExample.TwoLimitSequence)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.TwoLimitSequence)) ∧
    (¬(RegularSpace TopologyByExample.TwoLimitSequence)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(NormalSpace TopologyByExample.TwoLimitSequence)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.TwoLimitSequence)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(PreconnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.TwoLimitSequence)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.TwoLimitSequence) ∧ (TotallyDisconnectedSpace
    TopologyByExample.TwoLimitSequence) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.TwoLimitSequence)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.TwoLimitSequence)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.TwoLimitSequence) ∧ (¬(DiscreteTopology TopologyByExample.TwoLimitSequence))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.TwoLimitSequence)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.TwoLimitSequence)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.TwoLimitSequence) ∧
    (CompactSpace TopologyByExample.TwoLimitSequence) ∧ (ParacompactSpace
    TopologyByExample.TwoLimitSequence) := ⟨Shared02.fact1182, Shared02.fact1181,
    Shared02.fact1177, Shared02.fact1178, Shared02.fact1179, Shared02.fact1175, Shared02.fact1176,
    fact613, fact1701, fact1704, fact1715, fact1718, fact2091, fact17, fact19, fact21, fact2815,
    fact2816, fact1725, Shared02.fact1184, Shared02.fact1183, Shared02.fact1185, fact630,
    Shared02.fact1180, fact16, fact1736, fact1739, fact859, fact856, fact2044⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1433 : Core.studyRow (TopologyByExample.TwoLimitSequence) = (fun i ↦ (949485571 :
    Nat).testBit i.val) :=
  Core.mk_realises 949485571 (dec_true Shared02.fact1182) (dec_true Shared02.fact1181) (dec_false
    Shared02.fact1177) (dec_false Shared02.fact1178) (dec_false Shared02.fact1179) (dec_false
    Shared02.fact1175) (dec_false Shared02.fact1176) (dec_false fact613) (dec_false fact1701)
    (dec_false fact1704) (dec_false fact1715) (dec_false fact1718) (dec_false fact2091) (dec_false
    fact17) (dec_false fact19) (dec_false fact21) (dec_false fact2815) (dec_false fact2816)
    (dec_false fact1725) (dec_true Shared02.fact1184) (dec_true Shared02.fact1183) (dec_false
    Shared02.fact1185) (dec_false fact630) (dec_true Shared02.fact1180) (dec_false fact16)
    (dec_false fact1736) (dec_false fact1739) (dec_true fact859) (dec_true fact856) (dec_true
    fact2044)

/-- Existence of the indicated topological profile. -/
theorem existsRow1433 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (949485571 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.TwoLimitSequence), inferInstance, realises1433⟩
-- 111111111100000000000000011111: sum(warsaw-circle, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1436 : (T0Space ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (T1Space ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (T2Space ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (T25Space ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧ (RegularSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))
    ∧ (NormalSpace ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧
    (CompletelyNormalSpace ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.WarsawCircle)
    ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)))) ∧
    (TopologicalSpace.MetrizableSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (CompactSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle))) := ⟨fact2817, fact2818, fact2819, fact2820, fact2821,
    fact2822, fact2823, fact2824, fact2825, fact2826, fact2827, fact2828, fact2829, fact2830,
    fact2831, fact2832, fact2833, fact2835, fact2836, fact2834, fact2837, fact2838, fact2839,
    fact2840, fact2841, fact2842, fact2843, fact2844, fact2845, fact2846⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1436 : Core.studyRow ((TopologyByExample.WarsawCircle) ⊕
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (1040188415 : Nat).testBit i.val) :=
  Core.mk_realises 1040188415 (dec_true fact2817) (dec_true fact2818) (dec_true fact2819) (dec_true
    fact2820) (dec_true fact2821) (dec_true fact2822) (dec_true fact2823) (dec_true fact2824)
    (dec_true fact2825) (dec_true fact2826) (dec_false fact2827) (dec_false fact2828) (dec_false
    fact2829) (dec_false fact2830) (dec_false fact2831) (dec_false fact2832) (dec_false fact2833)
    (dec_false fact2835) (dec_false fact2836) (dec_false fact2834) (dec_false fact2837) (dec_false
    fact2838) (dec_false fact2839) (dec_false fact2840) (dec_false fact2841) (dec_true fact2842)
    (dec_true fact2843) (dec_true fact2844) (dec_true fact2845) (dec_true fact2846)

/-- Existence of the indicated topological profile. -/
theorem existsRow1436 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040188415 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.WarsawCircle) ⊕ (TopologyByExample.WarsawCircle)), inferInstance,
    realises1436⟩
-- 111111111111100000000000011111: warsaw-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1438 : (T0Space TopologyByExample.WarsawCircle) ∧ (T1Space
    TopologyByExample.WarsawCircle) ∧ (T2Space TopologyByExample.WarsawCircle) ∧ (T25Space
    TopologyByExample.WarsawCircle) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.WarsawCircle) ∧ (RegularSpace TopologyByExample.WarsawCircle) ∧
    (CompletelyRegularSpace TopologyByExample.WarsawCircle) ∧ (NormalSpace
    TopologyByExample.WarsawCircle) ∧ (CompletelyNormalSpace TopologyByExample.WarsawCircle) ∧
    (PerfectlyNormalSpace TopologyByExample.WarsawCircle) ∧ (PreconnectedSpace
    TopologyByExample.WarsawCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.WarsawCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.WarsawCircle) ∧ (¬(LocallyConnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(LocallyPathConnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.WarsawCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.WarsawCircle)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.WarsawCircle)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.WarsawCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.WarsawCircle)) ∧ (TopologicalSpace.MetrizableSpace
    TopologyByExample.WarsawCircle) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.WarsawCircle) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.WarsawCircle) ∧ (CompactSpace TopologyByExample.WarsawCircle) ∧
    (ParacompactSpace TopologyByExample.WarsawCircle) := ⟨Shared01.fact727, Shared03.fact371,
    Shared03.fact370, Shared00.fact1066, Shared00.fact1052, Shared03.fact377, Shared03.fact380,
    Shared03.fact392, Shared03.fact375, Shared03.fact374, Shared03.fact383, Shared03.fact397,
    Shared03.fact396, Shared03.fact390, Shared02.fact896, Shared00.fact1056, Shared00.fact1049,
    Shared00.fact1053, Shared00.fact1060, Shared01.fact707, Shared01.fact720, Shared00.fact1064,
    Shared00.fact1067, Shared00.fact1059, Shared01.fact719, Shared03.fact369, Shared03.fact368,
    Shared03.fact387, Shared03.fact378, Shared03.fact394⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1438 : Core.studyRow (TopologyByExample.WarsawCircle) = (fun i ↦ (1040195583 :
    Nat).testBit i.val) :=
  Core.mk_realises 1040195583 (dec_true Shared01.fact727) (dec_true Shared03.fact371) (dec_true
    Shared03.fact370) (dec_true Shared00.fact1066) (dec_true Shared00.fact1052) (dec_true
    Shared03.fact377) (dec_true Shared03.fact380) (dec_true Shared03.fact392) (dec_true
    Shared03.fact375) (dec_true Shared03.fact374) (dec_true Shared03.fact383) (dec_true
    Shared03.fact397) (dec_true Shared03.fact396) (dec_false Shared03.fact390) (dec_false
    Shared02.fact896) (dec_false Shared00.fact1056) (dec_false Shared00.fact1049) (dec_false
    Shared00.fact1053) (dec_false Shared00.fact1060) (dec_false Shared01.fact707) (dec_false
    Shared01.fact720) (dec_false Shared00.fact1064) (dec_false Shared00.fact1067) (dec_false
    Shared00.fact1059) (dec_false Shared01.fact719) (dec_true Shared03.fact369) (dec_true
    Shared03.fact368) (dec_true Shared03.fact387) (dec_true Shared03.fact378) (dec_true
    Shared03.fact394)

/-- Existence of the indicated topological profile. -/
theorem existsRow1438 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040195583 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.WarsawCircle), inferInstance, realises1438⟩
-- 111111111100011100000000011111: sum(unit-interval, unit-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1439 : (T0Space ((unitInterval) ⊕ (unitInterval))) ∧ (T1Space ((unitInterval) ⊕
    (unitInterval))) ∧ (T2Space ((unitInterval) ⊕ (unitInterval))) ∧ (T25Space ((unitInterval) ⊕
    (unitInterval))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ⊕
    (unitInterval))) ∧ (RegularSpace ((unitInterval) ⊕ (unitInterval))) ∧ (CompletelyRegularSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (NormalSpace ((unitInterval) ⊕ (unitInterval))) ∧
    (CompletelyNormalSpace ((unitInterval) ⊕ (unitInterval))) ∧ (PerfectlyNormalSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (¬(PreconnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (LocallyConnectedSpace ((unitInterval) ⊕ (unitInterval))) ∧ (LocallyPathConnectedSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ⊕
    (unitInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((unitInterval) ⊕ (unitInterval))))
    ∧ (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((unitInterval) ⊕ (unitInterval)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) ⊕ (unitInterval)))) ∧ (¬(ZeroDimensionalSpace ((unitInterval) ⊕
    (unitInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace ((unitInterval) ⊕ (unitInterval)))) ∧
    (¬(DiscreteTopology ((unitInterval) ⊕ (unitInterval)))) ∧ (TopologicalSpace.MetrizableSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((unitInterval) ⊕ (unitInterval))) ∧ (CompactSpace ((unitInterval) ⊕ (unitInterval))) ∧
    (ParacompactSpace ((unitInterval) ⊕ (unitInterval))) := ⟨fact2847, fact2848, fact2849,
    fact2850, fact2851, fact2852, fact2853, fact2854, fact2855, fact2856, fact2857, fact2858,
    fact2859, fact2860, fact2861, fact2862, fact2863, fact2865, fact2866, fact2864, fact2867,
    fact2868, fact2869, fact2870, fact2871, fact2872, fact2873, fact2874, fact2875, fact2876⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1439 : Core.studyRow ((unitInterval) ⊕ (unitInterval)) = (fun i ↦ (1040245759 :
    Nat).testBit i.val) :=
  Core.mk_realises 1040245759 (dec_true fact2847) (dec_true fact2848) (dec_true fact2849) (dec_true
    fact2850) (dec_true fact2851) (dec_true fact2852) (dec_true fact2853) (dec_true fact2854)
    (dec_true fact2855) (dec_true fact2856) (dec_false fact2857) (dec_false fact2858) (dec_false
    fact2859) (dec_true fact2860) (dec_true fact2861) (dec_true fact2862) (dec_false fact2863)
    (dec_false fact2865) (dec_false fact2866) (dec_false fact2864) (dec_false fact2867) (dec_false
    fact2868) (dec_false fact2869) (dec_false fact2870) (dec_false fact2871) (dec_true fact2872)
    (dec_true fact2873) (dec_true fact2874) (dec_true fact2875) (dec_true fact2876)

/-- Existence of the indicated topological profile. -/
theorem existsRow1439 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040245759 : Nat).testBit i.val) :=
  ⟨((unitInterval) ⊕ (unitInterval)), inferInstance, realises1439⟩
-- 111111111111111100000000011111: unit-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1440 : (T0Space unitInterval) ∧ (T1Space unitInterval) ∧ (T2Space unitInterval) ∧
    (T25Space unitInterval) ∧ (TopologyByExample.FunctionallyHausdorffSpace unitInterval) ∧
    (RegularSpace unitInterval) ∧ (CompletelyRegularSpace unitInterval) ∧ (NormalSpace
    unitInterval) ∧ (CompletelyNormalSpace unitInterval) ∧ (PerfectlyNormalSpace unitInterval) ∧
    (PreconnectedSpace unitInterval) ∧ (TopologyByExample.PathPreconnectedSpace unitInterval) ∧
    (TopologyByExample.ArcConnectedSpace unitInterval) ∧ (LocallyConnectedSpace unitInterval) ∧
    (LocallyPathConnectedSpace unitInterval) ∧ (TopologyByExample.LocallyArcConnectedSpace
    unitInterval) ∧ (¬(TopologyByExample.BiconnectedSpace unitInterval)) ∧
    (¬(TopologyByExample.HasDispersionPoint unitInterval)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace unitInterval)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace unitInterval)) ∧ (¬(TotallyDisconnectedSpace
    unitInterval)) ∧ (¬(TotallySeparatedSpace unitInterval)) ∧ (¬(ZeroDimensionalSpace
    unitInterval)) ∧ (¬(TopologyByExample.ScatteredSpace unitInterval)) ∧ (¬(DiscreteTopology
    unitInterval)) ∧ (TopologicalSpace.MetrizableSpace unitInterval) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace unitInterval) ∧
    (TopologyByExample.CountablyMetacompactSpace unitInterval) ∧ (CompactSpace unitInterval) ∧
    (ParacompactSpace unitInterval) := ⟨Shared01.fact1119, Shared01.fact1105, Shared01.fact1104,
    Shared01.fact1123, Shared01.fact1103, Shared01.fact1091, Shared01.fact1092, Shared01.fact1111,
    Shared01.fact1090, Shared01.fact1096, Shared01.fact1094, Shared01.fact1113, Shared01.fact1080,
    Shared01.fact1109, Shared01.fact1110, Shared01.fact1081, Shared01.fact1084, Shared01.fact1108,
    Shared01.fact1118, Shared01.fact1121, Shared01.fact1120, Shared01.fact1122, Shared01.fact1124,
    Shared01.fact1115, Shared01.fact1083, Shared01.fact1086, Shared01.fact1088, Shared01.fact1098,
    Shared01.fact1085, Shared01.fact1112⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1440 : Core.studyRow (unitInterval) = (fun i ↦ (1040252927 : Nat).testBit i.val) :=
  Core.mk_realises 1040252927 (dec_true Shared01.fact1119) (dec_true Shared01.fact1105) (dec_true
    Shared01.fact1104) (dec_true Shared01.fact1123) (dec_true Shared01.fact1103) (dec_true
    Shared01.fact1091) (dec_true Shared01.fact1092) (dec_true Shared01.fact1111) (dec_true
    Shared01.fact1090) (dec_true Shared01.fact1096) (dec_true Shared01.fact1094) (dec_true
    Shared01.fact1113) (dec_true Shared01.fact1080) (dec_true Shared01.fact1109) (dec_true
    Shared01.fact1110) (dec_true Shared01.fact1081) (dec_false Shared01.fact1084) (dec_false
    Shared01.fact1108) (dec_false Shared01.fact1118) (dec_false Shared01.fact1121) (dec_false
    Shared01.fact1120) (dec_false Shared01.fact1122) (dec_false Shared01.fact1124) (dec_false
    Shared01.fact1115) (dec_false Shared01.fact1083) (dec_true Shared01.fact1086) (dec_true
    Shared01.fact1088) (dec_true Shared01.fact1098) (dec_true Shared01.fact1085) (dec_true
    Shared01.fact1112)

/-- Existence of the indicated topological profile. -/
theorem existsRow1440 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040252927 : Nat).testBit i.val) :=
  ⟨(unitInterval), inferInstance, realises1440⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard15
