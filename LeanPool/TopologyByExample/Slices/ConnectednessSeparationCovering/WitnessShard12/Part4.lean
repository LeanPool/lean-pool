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
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.IrregularLattice
public import LeanPool.TopologyByExample.Spaces.IrregularLatticeBernsteinSpace
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.NaturalsContinuumPower
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.Pseudocircle
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.RationalSequenceCompactification
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RayExtensionComb
public import LeanPool.TopologyByExample.Spaces.RayExtensionRudinArc
public import LeanPool.TopologyByExample.Spaces.RealExtensions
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
public import LeanPool.TopologyByExample.Spaces.SuslinCantorCone
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.AlexandrovSpaces
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
import LeanPool.TopologyByExample.Theorems.ArcTransfers
import LeanPool.TopologyByExample.Theorems.BoundedClosedHausdorff
import LeanPool.TopologyByExample.Theorems.CWComplexProperties
import LeanPool.TopologyByExample.Theorems.CauchySequenceCompletion
import LeanPool.TopologyByExample.Theorems.ClosedDiscreteMetacompactExamples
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
import LeanPool.TopologyByExample.Theorems.SpecializationPairs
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard12.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1151 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2042, fact2043, fact2044, fact2045,
    fact2046, fact2047, fact2048, fact2049, fact2050, fact2051, fact2052, fact2053, fact2055,
    fact2056, fact2057, fact2058, fact2060, fact2061, fact2062, fact2063, fact2064, fact2065,
    fact2066, fact2067, fact2068, fact2069, fact2070, fact2071, fact2072, fact2073⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1151 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (771753983 : Nat).testBit i.val) :=
  Core.mk_realises 771753983 (dec_true fact2042) (dec_true fact2043) (dec_true fact2044) (dec_true
    fact2045) (dec_true fact2046) (dec_true fact2047) (dec_true fact2048) (dec_true fact2049)
    (dec_true fact2050) (dec_true fact2051) (dec_true fact2052) (dec_false fact2053) (dec_false
    fact2055) (dec_false fact2056) (dec_false fact2057) (dec_false fact2058) (dec_false fact2060)
    (dec_false fact2061) (dec_false fact2062) (dec_false fact2063) (dec_false fact2064) (dec_false
    fact2065) (dec_false fact2066) (dec_false fact2067) (dec_false fact2068) (dec_true fact2069)
    (dec_true fact2070) (dec_true fact2071) (dec_false fact2072) (dec_true fact2073)

/-- Existence of the indicated topological profile. -/
theorem existsRow1151 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (771753983 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.PseudoArcConstruction.Space)),
    inferInstance, realises1151⟩
-- 111111111111111100000000011101: real-line

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1154 : (T0Space ℝ) ∧ (T1Space ℝ) ∧ (T2Space ℝ) ∧ (T25Space ℝ) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ℝ) ∧ (RegularSpace ℝ) ∧ (CompletelyRegularSpace
    ℝ) ∧ (NormalSpace ℝ) ∧ (CompletelyNormalSpace ℝ) ∧ (PerfectlyNormalSpace ℝ) ∧
    (PreconnectedSpace ℝ) ∧ (TopologyByExample.PathPreconnectedSpace ℝ) ∧
    (TopologyByExample.ArcConnectedSpace ℝ) ∧ (LocallyConnectedSpace ℝ) ∧
    (LocallyPathConnectedSpace ℝ) ∧ (TopologyByExample.LocallyArcConnectedSpace ℝ) ∧
    (¬(TopologyByExample.BiconnectedSpace ℝ)) ∧ (¬(TopologyByExample.HasDispersionPoint ℝ)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ℝ)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ℝ)) ∧ (¬(TotallyDisconnectedSpace ℝ)) ∧
    (¬(TotallySeparatedSpace ℝ)) ∧ (¬(ZeroDimensionalSpace ℝ)) ∧
    (¬(TopologyByExample.ScatteredSpace ℝ)) ∧ (¬(DiscreteTopology ℝ)) ∧
    (TopologicalSpace.MetrizableSpace ℝ) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace ℝ) ∧
    (TopologyByExample.CountablyMetacompactSpace ℝ) ∧ (¬(CompactSpace ℝ)) ∧ (ParacompactSpace ℝ) :=
    ⟨Shared01.fact81, Shared01.fact67, Shared01.fact44, Shared00.fact965, Shared00.fact945,
    Shared03.fact820, Shared03.fact819, Shared01.fact216, Shared01.fact178, Shared01.fact218,
    Shared01.fact182, Shared01.fact181, Shared01.fact78, Shared01.fact207, Shared01.fact206,
    Shared00.fact954, Shared00.fact922, Shared00.fact948, Shared01.fact72, Shared00.fact962,
    Shared00.fact961, Shared00.fact963, Shared01.fact237, Shared01.fact79, Shared01.fact191,
    Shared01.fact217, Shared01.fact197, Shared01.fact188, Shared01.fact37, Shared01.fact221⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1154 : Core.studyRow (ℝ) = (fun i ↦ (771817471 : Nat).testBit i.val) :=
  Core.mk_realises 771817471 (dec_true Shared01.fact81) (dec_true Shared01.fact67) (dec_true
    Shared01.fact44) (dec_true Shared00.fact965) (dec_true Shared00.fact945) (dec_true
    Shared03.fact820) (dec_true Shared03.fact819) (dec_true Shared01.fact216) (dec_true
    Shared01.fact178) (dec_true Shared01.fact218) (dec_true Shared01.fact182) (dec_true
    Shared01.fact181) (dec_true Shared01.fact78) (dec_true Shared01.fact207) (dec_true
    Shared01.fact206) (dec_true Shared00.fact954) (dec_false Shared00.fact922) (dec_false
    Shared00.fact948) (dec_false Shared01.fact72) (dec_false Shared00.fact962) (dec_false
    Shared00.fact961) (dec_false Shared00.fact963) (dec_false Shared01.fact237) (dec_false
    Shared01.fact79) (dec_false Shared01.fact191) (dec_true Shared01.fact217) (dec_true
    Shared01.fact197) (dec_true Shared01.fact188) (dec_false Shared01.fact37) (dec_true
    Shared01.fact221)

/-- Existence of the indicated topological profile. -/
theorem existsRow1154 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (771817471 : Nat).testBit i.val) :=
  ⟨(ℝ), inferInstance, realises1154⟩
-- 000001110010000000000000000111: indiscrete-loop-blowup( pathless-cone(
--   rational-sequence-compactification))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1181 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence)))) := ⟨fact2074, fact2075, fact2076, fact2077,
    fact2078, fact2079, fact2080, fact2081, fact2082, fact2083, fact2084, fact2085, fact2086,
    fact2087, fact2088, fact2089, fact2090, fact2091, fact2092, fact2093, fact2094, fact2095,
    fact2096, fact2097, fact2098, fact2099, fact2100, fact2101, fact2102, fact2104⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1181 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) = (fun i ↦
    (939525344 : Nat).testBit i.val) :=
  Core.mk_realises 939525344 (dec_false fact2074) (dec_false fact2075) (dec_false fact2076)
    (dec_false fact2077) (dec_false fact2078) (dec_true fact2079) (dec_true fact2080) (dec_true
    fact2081) (dec_false fact2082) (dec_false fact2083) (dec_true fact2084) (dec_false fact2085)
    (dec_false fact2086) (dec_false fact2087) (dec_false fact2088) (dec_false fact2089) (dec_false
    fact2090) (dec_false fact2091) (dec_false fact2092) (dec_false fact2093) (dec_false fact2094)
    (dec_false fact2095) (dec_false fact2096) (dec_false fact2097) (dec_false fact2098) (dec_false
    fact2099) (dec_false fact2100) (dec_true fact2101) (dec_true fact2102) (dec_true fact2104)

/-- Existence of the indicated topological profile. -/
theorem existsRow1181 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525344 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))), inferInstance, realises1181⟩
-- 000001111110000000000000000111: indiscrete-loop-blowup(pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1187 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2105, fact2106, fact2107, fact2108,
    fact2109, fact2110, fact2111, fact2112, fact2113, fact2114, fact2115, fact2116, fact2117,
    fact2118, fact2119, fact2120, fact2121, fact2122, fact2123, fact2124, fact2125, fact2126,
    fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2133, fact2134⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1187 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (939526112 : Nat).testBit i.val) :=
  Core.mk_realises 939526112 (dec_false fact2105) (dec_false fact2106) (dec_false fact2107)
    (dec_false fact2108) (dec_false fact2109) (dec_true fact2110) (dec_true fact2111) (dec_true
    fact2112) (dec_true fact2113) (dec_true fact2114) (dec_true fact2115) (dec_false fact2116)
    (dec_false fact2117) (dec_false fact2118) (dec_false fact2119) (dec_false fact2120) (dec_false
    fact2121) (dec_false fact2122) (dec_false fact2123) (dec_false fact2124) (dec_false fact2125)
    (dec_false fact2126) (dec_false fact2127) (dec_false fact2128) (dec_false fact2129) (dec_false
    fact2130) (dec_false fact2131) (dec_true fact2132) (dec_true fact2133) (dec_true fact2134)

/-- Existence of the indicated topological profile. -/
theorem existsRow1187 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939526112 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PseudoArcConstruction.Space)),
    inferInstance, realises1187⟩
-- 000000010000010000000000000111: sum(long-circle, indiscrete-loop-blowup(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1215 : (¬(T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(CompletelyRegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace ((OnePoint TopologyByExample.OpenLongRay)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (LocallyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) := ⟨fact2135, fact2136, fact2137, fact2138, fact2139,
    fact2140, fact2141, fact2142, fact2143, fact2144, fact2146, fact2147, fact2148, fact2149,
    fact2150, fact2151, fact2152, fact2153, fact2154, fact2155, fact2156, fact2157, fact2158,
    fact2159, fact2160, fact2161, fact2162, fact2163, fact2165, fact2166⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1215 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))) = (fun i ↦
    (939532416 : Nat).testBit i.val) :=
  Core.mk_realises 939532416 (dec_false fact2135) (dec_false fact2136) (dec_false fact2137)
    (dec_false fact2138) (dec_false fact2139) (dec_false fact2140) (dec_false fact2141) (dec_true
    fact2142) (dec_false fact2143) (dec_false fact2144) (dec_false fact2146) (dec_false fact2147)
    (dec_false fact2148) (dec_true fact2149) (dec_false fact2150) (dec_false fact2151) (dec_false
    fact2152) (dec_false fact2153) (dec_false fact2154) (dec_false fact2155) (dec_false fact2156)
    (dec_false fact2157) (dec_false fact2158) (dec_false fact2159) (dec_false fact2160) (dec_false
    fact2161) (dec_false fact2162) (dec_true fact2163) (dec_true fact2165) (dec_true fact2166)

/-- Existence of the indicated topological profile. -/
theorem existsRow1215 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532416 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises1215⟩
-- 100000010000010000000000000111: sum(long-circle, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1216 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PerfectlyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros))) := ⟨fact2167, fact2168,
    fact2169, fact2170, fact2171, fact2172, fact2173, fact2174, fact2175, fact2176, fact2177,
    fact2178, fact2179, fact2180, fact2181, fact2182, fact2183, fact2184, fact2185, fact2186,
    fact2187, fact2188, fact2189, fact2190, fact2191, fact2192, fact2193, fact2194, fact2195,
    fact2196⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1216 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (939532417 : Nat).testBit i.val) :=
  Core.mk_realises 939532417 (dec_true fact2167) (dec_false fact2168) (dec_false fact2169)
    (dec_false fact2170) (dec_false fact2171) (dec_false fact2172) (dec_false fact2173) (dec_true
    fact2174) (dec_false fact2175) (dec_false fact2176) (dec_false fact2177) (dec_false fact2178)
    (dec_false fact2179) (dec_true fact2180) (dec_false fact2181) (dec_false fact2182) (dec_false
    fact2183) (dec_false fact2184) (dec_false fact2185) (dec_false fact2186) (dec_false fact2187)
    (dec_false fact2188) (dec_false fact2189) (dec_false fact2190) (dec_false fact2191) (dec_false
    fact2192) (dec_false fact2193) (dec_true fact2194) (dec_true fact2195) (dec_true fact2196)

/-- Existence of the indicated topological profile. -/
theorem existsRow1216 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532417 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises1216⟩
-- 100000010011010000000000000111: wedge(long-circle, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1238 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))) := ⟨fact2197,
    fact2198, fact2199, fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2206,
    fact2207, fact2208, fact2209, fact2210, fact2211, fact2212, fact2213, fact2214, fact2215,
    fact2216, fact2217, fact2218, fact2219, fact2220, fact2221, fact2222, fact2223, fact2224,
    fact2225, fact2226⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1238 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (939535489 :
    Nat).testBit i.val) :=
  Core.mk_realises 939535489 (dec_true fact2197) (dec_false fact2198) (dec_false fact2199)
    (dec_false fact2200) (dec_false fact2201) (dec_false fact2202) (dec_false fact2203) (dec_true
    fact2204) (dec_false fact2205) (dec_false fact2206) (dec_true fact2207) (dec_true fact2208)
    (dec_false fact2209) (dec_true fact2210) (dec_false fact2211) (dec_false fact2212) (dec_false
    fact2213) (dec_false fact2214) (dec_false fact2215) (dec_false fact2216) (dec_false fact2217)
    (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false fact2221) (dec_false
    fact2222) (dec_false fact2223) (dec_true fact2224) (dec_true fact2225) (dec_true fact2226)

/-- Existence of the indicated topological profile. -/
theorem existsRow1238 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535489 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)), inferInstance, realises1238⟩
-- 100000010011110000000000000111: uniform-cone(wedge(long-circle, poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1247 : (T0Space (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T1Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    (TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros)))) := ⟨fact2227, fact2228,
    fact2229, fact2230, fact2231, fact2232, fact2233, fact2236, fact2237, fact2238, fact2240,
    fact2239, fact2241, fact2242, fact2243, fact2244, fact2246, fact2247, fact2248, fact2249,
    fact2250, fact2251, fact2252, fact2253, fact2255, fact2254, fact2256, fact2257, fact2258,
    fact2259⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1247 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (939539585 : Nat).testBit i.val) :=
  Core.mk_realises 939539585 (dec_true fact2227) (dec_false fact2228) (dec_false fact2229)
    (dec_false fact2230) (dec_false fact2231) (dec_false fact2232) (dec_false fact2233) (dec_true
    fact2236) (dec_false fact2237) (dec_false fact2238) (dec_true fact2240) (dec_true fact2239)
    (dec_true fact2241) (dec_true fact2242) (dec_false fact2243) (dec_false fact2244) (dec_false
    fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false fact2249) (dec_false fact2250)
    (dec_false fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false fact2255) (dec_false
    fact2254) (dec_false fact2256) (dec_true fact2257) (dec_true fact2258) (dec_true fact2259)

/-- Existence of the indicated topological profile. -/
theorem existsRow1247 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939539585 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.PosetTwoZeros))), inferInstance,
    realises1247⟩
-- 100000000000011000000000000111: sum(overlapping-interval, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1255 : (T0Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros))))
    ∧ (¬(CompletelyRegularSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(NormalSpace ((TopologyByExample.OverlappingInterval)
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros))) := ⟨fact2260,
    fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269,
    fact2270, fact2271, fact2272, fact2273, fact2274, fact2275, fact2276, fact2277, fact2278,
    fact2279, fact2280, fact2281, fact2282, fact2283, fact2284, fact2285, fact2286, fact2287,
    fact2288, fact2289⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1255 : Core.studyRow ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (939548673 : Nat).testBit i.val) :=
  Core.mk_realises 939548673 (dec_true fact2260) (dec_false fact2261) (dec_false fact2262)
    (dec_false fact2263) (dec_false fact2264) (dec_false fact2265) (dec_false fact2266) (dec_false
    fact2267) (dec_false fact2268) (dec_false fact2269) (dec_false fact2270) (dec_false fact2271)
    (dec_false fact2272) (dec_true fact2273) (dec_true fact2274) (dec_false fact2275) (dec_false
    fact2276) (dec_false fact2277) (dec_false fact2278) (dec_false fact2279) (dec_false fact2280)
    (dec_false fact2281) (dec_false fact2282) (dec_false fact2283) (dec_false fact2284) (dec_false
    fact2285) (dec_false fact2286) (dec_true fact2287) (dec_true fact2288) (dec_true fact2289)

/-- Existence of the indicated topological profile. -/
theorem existsRow1255 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548673 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises1255⟩
-- 000000010000011000000000000111: sum(poset-two-zeros, indiscrete-loop-blowup(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1257 : (¬(T0Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.PosetTwoZeros)
    ⊕ (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (LocallyConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(DiscreteTopology ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) := ⟨fact2290,
    fact2291, fact2292, fact2293, fact2294, fact2295, fact2296, fact2297, fact2298, fact2299,
    fact2300, fact2301, fact2302, fact2303, fact2304, fact2305, fact2306, fact2307, fact2308,
    fact2309, fact2310, fact2311, fact2312, fact2313, fact2314, fact2315, fact2316, fact2317,
    fact2318, fact2319⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1257 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))) = (fun i ↦
    (939548800 : Nat).testBit i.val) :=
  Core.mk_realises 939548800 (dec_false fact2290) (dec_false fact2291) (dec_false fact2292)
    (dec_false fact2293) (dec_false fact2294) (dec_false fact2295) (dec_false fact2296) (dec_true
    fact2297) (dec_false fact2298) (dec_false fact2299) (dec_false fact2300) (dec_false fact2301)
    (dec_false fact2302) (dec_true fact2303) (dec_true fact2304) (dec_false fact2305) (dec_false
    fact2306) (dec_false fact2307) (dec_false fact2308) (dec_false fact2309) (dec_false fact2310)
    (dec_false fact2311) (dec_false fact2312) (dec_false fact2313) (dec_false fact2314) (dec_false
    fact2315) (dec_false fact2316) (dec_true fact2317) (dec_true fact2318) (dec_true fact2319)

/-- Existence of the indicated topological profile. -/
theorem existsRow1257 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548800 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises1257⟩
-- 100000010000011000000000000111: sum(poset-two-zeros, uniform-cone(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1258 : (T0Space ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T1Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PreconnectedSpace ((TopologyByExample.PosetTwoZeros)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology ((TopologyByExample.PosetTwoZeros)
    ⊕ (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) := ⟨fact2321, fact2322,
    fact2323, fact2324, fact2325, fact2326, fact2327, fact2329, fact2330, fact2331, fact2333,
    fact2334, fact2335, fact2337, fact2339, fact2340, fact2341, fact2342, fact2343, fact2344,
    fact2345, fact2346, fact2347, fact2349, fact2350, fact2351, fact2352, fact2354, fact2356,
    fact2358⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1258 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (939548801 :
    Nat).testBit i.val) :=
  Core.mk_realises 939548801 (dec_true fact2321) (dec_false fact2322) (dec_false fact2323)
    (dec_false fact2324) (dec_false fact2325) (dec_false fact2326) (dec_false fact2327) (dec_true
    fact2329) (dec_false fact2330) (dec_false fact2331) (dec_false fact2333) (dec_false fact2334)
    (dec_false fact2335) (dec_true fact2337) (dec_true fact2339) (dec_false fact2340) (dec_false
    fact2341) (dec_false fact2342) (dec_false fact2343) (dec_false fact2344) (dec_false fact2345)
    (dec_false fact2346) (dec_false fact2347) (dec_false fact2349) (dec_false fact2350) (dec_false
    fact2351) (dec_false fact2352) (dec_true fact2354) (dec_true fact2356) (dec_true fact2358)

/-- Existence of the indicated topological profile. -/
theorem existsRow1258 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548801 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises1258⟩
-- 000000010011011000000000000111: indiscrete-loop-blowup(poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1267 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros))) := ⟨fact1645, fact1647, fact1651, fact1653, fact1655,
    fact1650, fact1658, fact1660, fact1662, fact1664, fact1666, fact1668, fact1670, fact1672,
    fact1674, fact1676, fact2359, fact2360, fact1679, fact1682, fact1684, fact1686, fact1688,
    fact1690, fact1692, fact1694, fact1696, fact1698, fact2164, fact1701⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1267 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (939551872 : Nat).testBit i.val) :=
  Core.mk_realises 939551872 (dec_false fact1645) (dec_false fact1647) (dec_false fact1651)
    (dec_false fact1653) (dec_false fact1655) (dec_false fact1650) (dec_false fact1658) (dec_true
    fact1660) (dec_false fact1662) (dec_false fact1664) (dec_true fact1666) (dec_true fact1668)
    (dec_false fact1670) (dec_true fact1672) (dec_true fact1674) (dec_false fact1676) (dec_false
    fact2359) (dec_false fact2360) (dec_false fact1679) (dec_false fact1682) (dec_false fact1684)
    (dec_false fact1686) (dec_false fact1688) (dec_false fact1690) (dec_false fact1692) (dec_false
    fact1694) (dec_false fact1696) (dec_true fact1698) (dec_true fact2164) (dec_true fact1701)

/-- Existence of the indicated topological profile. -/
theorem existsRow1267 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551872 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises1267⟩
-- 100000010011011000000000000111: wedge(poset-two-zeros, uniform-cone(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1268 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) := ⟨fact2362, fact2363,
    fact2364, fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371, fact2374,
    fact2375, fact2376, fact2377, fact2378, fact2379, fact2382, fact2383, fact2381, fact2384,
    fact2385, fact2386, fact2387, fact2388, fact2389, fact2390, fact2391, fact2392, fact2393,
    fact2394⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1268 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.PosetTwoZeros) (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (939551873 : Nat).testBit i.val) :=
  Core.mk_realises 939551873 (dec_true fact2362) (dec_false fact2363) (dec_false fact2364)
    (dec_false fact2365) (dec_false fact2366) (dec_false fact2367) (dec_false fact2368) (dec_true
    fact2369) (dec_false fact2370) (dec_false fact2371) (dec_true fact2374) (dec_true fact2375)
    (dec_false fact2376) (dec_true fact2377) (dec_true fact2378) (dec_false fact2379) (dec_false
    fact2382) (dec_false fact2383) (dec_false fact2381) (dec_false fact2384) (dec_false fact2385)
    (dec_false fact2386) (dec_false fact2387) (dec_false fact2388) (dec_false fact2389) (dec_false
    fact2390) (dec_false fact2391) (dec_true fact2392) (dec_true fact2393) (dec_true fact2394)

/-- Existence of the indicated topological profile. -/
theorem existsRow1268 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551873 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.PosetTwoZeros)
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))), inferInstance,
    realises1268⟩
-- 000000010011111000000000000111: indiscrete-loop-blowup(uniform-cone(poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1277 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros)))) := ⟨fact2395, fact2396, fact2401, fact2402, fact2403,
    fact2400, fact2405, fact2406, fact2408, fact2410, fact2411, fact2412, fact2414, fact2415,
    fact2416, fact2417, fact2418, fact2419, fact2420, fact2421, fact2422, fact2423, fact2424,
    fact2425, fact2426, fact2427, fact2428, fact2429, fact2430, fact2431⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1277 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.UniformCone (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (939555968 :
    Nat).testBit i.val) :=
  Core.mk_realises 939555968 (dec_false fact2395) (dec_false fact2396) (dec_false fact2401)
    (dec_false fact2402) (dec_false fact2403) (dec_false fact2400) (dec_false fact2405) (dec_true
    fact2406) (dec_false fact2408) (dec_false fact2410) (dec_true fact2411) (dec_true fact2412)
    (dec_true fact2414) (dec_true fact2415) (dec_true fact2416) (dec_false fact2417) (dec_false
    fact2418) (dec_false fact2419) (dec_false fact2420) (dec_false fact2421) (dec_false fact2422)
    (dec_false fact2423) (dec_false fact2424) (dec_false fact2425) (dec_false fact2426) (dec_false
    fact2427) (dec_false fact2428) (dec_true fact2429) (dec_true fact2430) (dec_true fact2431)

/-- Existence of the indicated topological profile. -/
theorem existsRow1277 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939555968 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.UniformCone
    (TopologyByExample.PosetTwoZeros))), inferInstance, realises1277⟩
-- 100000000000011100000000000111: sum(overlapping-interval, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1285 : (T0Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space ((TopologyByExample.OverlappingInterval)
    ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(RegularSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(NormalSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (ParacompactSpace ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval))) := ⟨fact2432, fact2433, fact2434, fact2435, fact2436,
    fact2437, fact2438, fact2439, fact2440, fact2441, fact2442, fact2443, fact2444, fact2445,
    fact2446, fact2447, fact2448, fact2449, fact2450, fact2451, fact2452, fact2453, fact2454,
    fact2455, fact2456, fact2457, fact2458, fact2459, fact2460, fact2461⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1285 : Core.studyRow ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (939581441 : Nat).testBit i.val) :=
  Core.mk_realises 939581441 (dec_true fact2432) (dec_false fact2433) (dec_false fact2434)
    (dec_false fact2435) (dec_false fact2436) (dec_false fact2437) (dec_false fact2438) (dec_false
    fact2439) (dec_false fact2440) (dec_false fact2441) (dec_false fact2442) (dec_false fact2443)
    (dec_false fact2444) (dec_true fact2445) (dec_true fact2446) (dec_true fact2447) (dec_false
    fact2448) (dec_false fact2449) (dec_false fact2450) (dec_false fact2451) (dec_false fact2452)
    (dec_false fact2453) (dec_false fact2454) (dec_false fact2455) (dec_false fact2456) (dec_false
    fact2457) (dec_false fact2458) (dec_true fact2459) (dec_true fact2460) (dec_true fact2461)

/-- Existence of the indicated topological profile. -/
theorem existsRow1285 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939581441 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.OverlappingInterval)),
    inferInstance, realises1285⟩
-- 100000011011000011100000000111: open-extension(rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1373 : (T0Space (TopologyByExample.OpenExtension (ℚ))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(T2Space (TopologyByExample.OpenExtension (ℚ)))) ∧
    (¬(T25Space (TopologyByExample.OpenExtension (ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension (ℚ)))) ∧
    (¬(RegularSpace (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (NormalSpace (TopologyByExample.OpenExtension (ℚ))) ∧
    (CompletelyNormalSpace (TopologyByExample.OpenExtension (ℚ))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (PreconnectedSpace (TopologyByExample.OpenExtension
    (ℚ))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.OpenExtension (ℚ))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.OpenExtension (ℚ)))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.OpenExtension (ℚ))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.OpenExtension (ℚ))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.OpenExtension (ℚ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (ℚ)))) ∧ (¬(DiscreteTopology (TopologyByExample.OpenExtension
    (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.OpenExtension (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension (ℚ))) ∧
    (CompactSpace (TopologyByExample.OpenExtension (ℚ))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (ℚ))) := ⟨Shared00.fact906, Shared00.fact907,
    Shared00.fact908, Shared00.fact913, Shared00.fact876, Shared00.fact901, Shared00.fact873,
    Shared00.fact898, Shared00.fact872, Shared00.fact900, Shared00.fact874, Shared00.fact899,
    Shared00.fact868, Shared00.fact895, Shared00.fact896, Shared00.fact892, fact2462,
    Shared00.fact887, fact2463, Shared00.fact910, Shared00.fact909, Shared00.fact911,
    Shared00.fact914, Shared00.fact905, Shared00.fact875, Shared00.fact897, Shared00.fact869,
    fact2465, fact2466, fact2467⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1373 : Core.studyRow (TopologyByExample.OpenExtension (ℚ)) = (fun i ↦ (939986305 :
    Nat).testBit i.val) :=
  Core.mk_realises 939986305 (dec_true Shared00.fact906) (dec_false Shared00.fact907) (dec_false
    Shared00.fact908) (dec_false Shared00.fact913) (dec_false Shared00.fact876) (dec_false
    Shared00.fact901) (dec_false Shared00.fact873) (dec_true Shared00.fact898) (dec_true
    Shared00.fact872) (dec_false Shared00.fact900) (dec_true Shared00.fact874) (dec_true
    Shared00.fact899) (dec_false Shared00.fact868) (dec_false Shared00.fact895) (dec_false
    Shared00.fact896) (dec_false Shared00.fact892) (dec_true fact2462) (dec_true Shared00.fact887)
    (dec_true fact2463) (dec_false Shared00.fact910) (dec_false Shared00.fact909) (dec_false
    Shared00.fact911) (dec_false Shared00.fact914) (dec_false Shared00.fact905) (dec_false
    Shared00.fact875) (dec_false Shared00.fact897) (dec_false Shared00.fact869) (dec_true fact2465)
    (dec_true fact2466) (dec_true fact2467)

/-- Existence of the indicated topological profile. -/
theorem existsRow1373 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939986305 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (ℚ)), inferInstance, realises1373⟩
-- 111111110000000000010000000111: wedge( cantor-set, pathless-cone(
--   rational-sequence-compactification))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1376 : (T0Space (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (T25Space (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (RegularSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) := ⟨fact2468, fact2469, fact2470, fact2471, fact2472,
    fact2473, fact2474, fact2475, fact2476, fact2477, fact2478, fact2479, fact2480, fact2481,
    fact2482, fact2483, fact2484, fact2485, fact2486, fact2487, fact2489, fact2491, fact2493,
    fact2494, fact2495, fact2497, fact2499, fact2500, fact2501, fact2502⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1376 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) = (fun i ↦
    (940048639 : Nat).testBit i.val) :=
  Core.mk_realises 940048639 (dec_true fact2468) (dec_true fact2469) (dec_true fact2470) (dec_true
    fact2471) (dec_true fact2472) (dec_true fact2473) (dec_true fact2474) (dec_true fact2475)
    (dec_false fact2476) (dec_false fact2477) (dec_false fact2478) (dec_false fact2479) (dec_false
    fact2480) (dec_false fact2481) (dec_false fact2482) (dec_false fact2483) (dec_false fact2484)
    (dec_false fact2485) (dec_false fact2486) (dec_true fact2487) (dec_false fact2489) (dec_false
    fact2491) (dec_false fact2493) (dec_false fact2494) (dec_false fact2495) (dec_false fact2497)
    (dec_false fact2499) (dec_true fact2500) (dec_true fact2501) (dec_true fact2502)

/-- Existence of the indicated topological profile. -/
theorem existsRow1376 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940048639 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))), inferInstance, realises1376⟩
-- 111111110010000000010000000111: pathless-cone(rational-sequence-compactification)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1380 : (T0Space (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T1Space (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T2Space (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T25Space (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) ∧ (RegularSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) ∧
    (CompletelyRegularSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (NormalSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (PreconnectedSpace (TopologyByExample.PathlessCone
    (OnePoint TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(DiscreteTopology (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) ∧ (CompactSpace
    (TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence))) ∧
    (ParacompactSpace (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence))) := ⟨fact906, fact911, fact915, fact918, fact922, fact925,
    fact927, fact931, fact937, fact966, fact940, fact956, fact958, fact953, fact961, fact963,
    fact969, fact970, fact968, fact945, fact2488, fact2490, fact2492, fact2503, fact954, fact2496,
    fact2498, fact987, fact930, fact2103⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1380 : Core.studyRow (TopologyByExample.PathlessCone (OnePoint
    TopologyByExample.RationalSequence)) = (fun i ↦ (940049663 : Nat).testBit i.val) :=
  Core.mk_realises 940049663 (dec_true fact906) (dec_true fact911) (dec_true fact915) (dec_true
    fact918) (dec_true fact922) (dec_true fact925) (dec_true fact927) (dec_true fact931) (dec_false
    fact937) (dec_false fact966) (dec_true fact940) (dec_false fact956) (dec_false fact958)
    (dec_false fact953) (dec_false fact961) (dec_false fact963) (dec_false fact969) (dec_false
    fact970) (dec_false fact968) (dec_true fact945) (dec_false fact2488) (dec_false fact2490)
    (dec_false fact2492) (dec_false fact2503) (dec_false fact954) (dec_false fact2496) (dec_false
    fact2498) (dec_true fact987) (dec_true fact930) (dec_true fact2103)

/-- Existence of the indicated topological profile. -/
theorem existsRow1380 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940049663 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PathlessCone (OnePoint TopologyByExample.RationalSequence)), inferInstance,
    realises1380⟩
-- 000001110000000000000010000111: sum(indiscrete-pair, rational-sequence-compactification)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1397 : (¬(T0Space ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (RegularSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧
    (CompletelyRegularSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (NormalSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ⊕
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool
    ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(PreconnectedSpace ((WithTopology
    Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((WithTopology
    Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(LocallyConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(LocallyPathConnectedSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((WithTopology
    Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ⊕
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (ZeroDimensionalSpace ((WithTopology Bool ⊤)
    ⊕ (OnePoint TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(DiscreteTopology
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (CompactSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) ∧ (ParacompactSpace ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence))) := ⟨fact2504, fact2505, fact2506, fact2507, fact2508,
    fact2509, fact2510, fact2511, fact2512, fact2513, fact2516, fact2517, fact2518, fact2519,
    fact2520, fact2521, fact2522, fact2523, fact2536, fact2537, fact2538, fact2539, fact2514,
    fact2540, fact2541, fact2542, fact2543, fact2544, fact2545, fact2546⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1397 : Core.studyRow ((WithTopology Bool ⊤) ⊕ (OnePoint
    TopologyByExample.RationalSequence)) = (fun i ↦ (943718624 : Nat).testBit i.val) :=
  Core.mk_realises 943718624 (dec_false fact2504) (dec_false fact2505) (dec_false fact2506)
    (dec_false fact2507) (dec_false fact2508) (dec_true fact2509) (dec_true fact2510) (dec_true
    fact2511) (dec_false fact2512) (dec_false fact2513) (dec_false fact2516) (dec_false fact2517)
    (dec_false fact2518) (dec_false fact2519) (dec_false fact2520) (dec_false fact2521) (dec_false
    fact2522) (dec_false fact2523) (dec_false fact2536) (dec_false fact2537) (dec_false fact2538)
    (dec_false fact2539) (dec_true fact2514) (dec_false fact2540) (dec_false fact2541) (dec_false
    fact2542) (dec_false fact2543) (dec_true fact2544) (dec_true fact2545) (dec_true fact2546)

/-- Existence of the indicated topological profile. -/
theorem existsRow1397 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (943718624 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) ⊕ (OnePoint TopologyByExample.RationalSequence)), inferInstance,
    realises1397⟩
-- 111111110000000000011110000111: countable-power(rational-sequence-compactification)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1406 : (T0Space (ℕ → (OnePoint TopologyByExample.RationalSequence))) ∧ (T1Space (ℕ
    → (OnePoint TopologyByExample.RationalSequence))) ∧ (T2Space (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (T25Space (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.FunctionallyHausdorffSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence))) ∧ (RegularSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (CompletelyRegularSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (NormalSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(CompletelyNormalSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(PerfectlyNormalSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(PreconnectedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(LocallyConnectedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(LocallyPathConnectedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.BiconnectedSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.HasDispersionPoint (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (ℕ → (OnePoint TopologyByExample.RationalSequence)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TotallyDisconnectedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TotallySeparatedSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (ZeroDimensionalSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.ScatteredSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(DiscreteTopology (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.MetrizableSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (ℕ →
    (OnePoint TopologyByExample.RationalSequence)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (ℕ → (OnePoint TopologyByExample.RationalSequence))) ∧ (CompactSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) ∧ (ParacompactSpace (ℕ → (OnePoint
    TopologyByExample.RationalSequence))) := ⟨fact2547, fact2548, fact2549, fact2550, fact2551,
    fact2552, fact2553, fact2555, fact2556, fact2557, fact2563, fact2565, fact2566, fact2567,
    fact2568, fact2569, fact2570, fact2571, fact2572, fact2573, fact2574, fact2575, fact2576,
    fact2578, fact2579, fact2582, fact2584, fact2587, fact2554, fact2588⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1406 : Core.studyRow (ℕ → (OnePoint TopologyByExample.RationalSequence)) = (fun i
    ↦ (947388671 : Nat).testBit i.val) :=
  Core.mk_realises 947388671 (dec_true fact2547) (dec_true fact2548) (dec_true fact2549) (dec_true
    fact2550) (dec_true fact2551) (dec_true fact2552) (dec_true fact2553) (dec_true fact2555)
    (dec_false fact2556) (dec_false fact2557) (dec_false fact2563) (dec_false fact2565) (dec_false
    fact2566) (dec_false fact2567) (dec_false fact2568) (dec_false fact2569) (dec_false fact2570)
    (dec_false fact2571) (dec_false fact2572) (dec_true fact2573) (dec_true fact2574) (dec_true
    fact2575) (dec_true fact2576) (dec_false fact2578) (dec_false fact2579) (dec_false fact2582)
    (dec_false fact2584) (dec_true fact2587) (dec_true fact2554) (dec_true fact2588)

/-- Existence of the indicated topological profile. -/
theorem existsRow1406 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947388671 : Nat).testBit i.val) :=
  ⟨(ℕ → (OnePoint TopologyByExample.RationalSequence)), inferInstance, realises1406⟩
-- 100000010000011000000001000111: sum(poset-two-zeros, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1415 : (T0Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PreconnectedSpace ((TopologyByExample.PosetTwoZeros)
    ⊕ (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros))) ∧
    (LocallyPathConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros))) := ⟨fact2589, fact2590, fact2591, fact2592, fact2593,
    fact2594, fact2595, fact2596, fact2597, fact2598, fact2599, fact2600, fact2601, fact2602,
    fact2603, fact2604, fact2605, fact2606, fact2607, fact2608, fact2609, fact2610, fact2611,
    fact2612, fact2613, fact2614, fact2615, fact2616, fact2617, fact2618⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1415 : Core.studyRow ((TopologyByExample.PosetTwoZeros) ⊕
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (947937409 : Nat).testBit i.val) :=
  Core.mk_realises 947937409 (dec_true fact2589) (dec_false fact2590) (dec_false fact2591)
    (dec_false fact2592) (dec_false fact2593) (dec_false fact2594) (dec_false fact2595) (dec_true
    fact2596) (dec_false fact2597) (dec_false fact2598) (dec_false fact2599) (dec_false fact2600)
    (dec_false fact2601) (dec_true fact2602) (dec_true fact2603) (dec_false fact2604) (dec_false
    fact2605) (dec_false fact2606) (dec_false fact2607) (dec_false fact2608) (dec_false fact2609)
    (dec_false fact2610) (dec_false fact2611) (dec_true fact2612) (dec_false fact2613) (dec_false
    fact2614) (dec_false fact2615) (dec_true fact2616) (dec_true fact2617) (dec_true fact2618)

/-- Existence of the indicated topological profile. -/
theorem existsRow1415 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (947937409 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.PosetTwoZeros) ⊕ (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises1415⟩
-- 100000000011000000100001000111: wedge( wedge( open-extension( khalimsky-omega-one),
--   pseudocircle), open-extension( open-extension( irregular-lattice)))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1418 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice))))) := ⟨fact2622,
    fact2630, fact2636, fact2638, fact2644, fact2645, fact2647, fact2649, fact2650, fact2651,
    fact2653, fact2656, fact2658, fact2659, fact2662, fact2665, fact2670, fact2669, fact2672,
    fact2674, fact2677, fact2679, fact2682, fact2684, fact2685, fact2687, fact2689, fact2694,
    fact2696, fact2699⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1418 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))
    (TopologyByExample.OpenExtension (TopologyByExample.OpenExtension
    (TopologyByExample.IrregularLattice)))) = (fun i ↦ (948177921 : Nat).testBit i.val) :=
  Core.mk_realises 948177921 (dec_true fact2622) (dec_false fact2630) (dec_false fact2636)
    (dec_false fact2638) (dec_false fact2644) (dec_false fact2645) (dec_false fact2647) (dec_false
    fact2649) (dec_false fact2650) (dec_false fact2651) (dec_true fact2653) (dec_true fact2656)
    (dec_false fact2658) (dec_false fact2659) (dec_false fact2662) (dec_false fact2665) (dec_false
    fact2670) (dec_false fact2669) (dec_true fact2672) (dec_false fact2674) (dec_false fact2677)
    (dec_false fact2679) (dec_false fact2682) (dec_true fact2684) (dec_false fact2685) (dec_false
    fact2687) (dec_false fact2689) (dec_true fact2694) (dec_true fact2696) (dec_true fact2699)

/-- Existence of the indicated topological profile. -/
theorem existsRow1418 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948177921 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) (TopologyByExample.OpenExtension
    (TopologyByExample.OpenExtension (TopologyByExample.IrregularLattice)))), inferInstance,
    realises1418⟩
-- 100000000011010000100001000111: wedge(open-extension(khalimsky-omega-one), pseudocircle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1422 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle))) := ⟨fact2621,
    fact2700, fact2701, fact2702, fact2703, fact2704, fact2705, fact2648, fact2706, fact2707,
    fact2652, fact2654, fact2708, fact2709, fact2710, fact2711, fact2713, fact2712, fact2671,
    fact2714, fact2715, fact2716, fact2717, fact2683, fact2718, fact2719, fact2720, fact2693,
    fact2695, fact2698⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1422 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.KhalimskyOmegaOne))
    (TopologyByExample.Pseudocircle)) = (fun i ↦ (948186113 : Nat).testBit i.val) :=
  Core.mk_realises 948186113 (dec_true fact2621) (dec_false fact2700) (dec_false fact2701)
    (dec_false fact2702) (dec_false fact2703) (dec_false fact2704) (dec_false fact2705) (dec_false
    fact2648) (dec_false fact2706) (dec_false fact2707) (dec_true fact2652) (dec_true fact2654)
    (dec_false fact2708) (dec_true fact2709) (dec_false fact2710) (dec_false fact2711) (dec_false
    fact2713) (dec_false fact2712) (dec_true fact2671) (dec_false fact2714) (dec_false fact2715)
    (dec_false fact2716) (dec_false fact2717) (dec_true fact2683) (dec_false fact2718) (dec_false
    fact2719) (dec_false fact2720) (dec_true fact2693) (dec_true fact2695) (dec_true fact2698)

/-- Existence of the indicated topological profile. -/
theorem existsRow1422 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948186113 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.KhalimskyOmegaOne)) (TopologyByExample.Pseudocircle)), inferInstance,
    realises1422⟩
-- 100000000011011000100001000111: pseudocircle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1424 : (T0Space TopologyByExample.Pseudocircle) ∧ (¬(T1Space
    TopologyByExample.Pseudocircle)) ∧ (¬(T2Space TopologyByExample.Pseudocircle)) ∧ (¬(T25Space
    TopologyByExample.Pseudocircle)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Pseudocircle)) ∧ (¬(RegularSpace TopologyByExample.Pseudocircle)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.Pseudocircle)) ∧ (¬(NormalSpace
    TopologyByExample.Pseudocircle)) ∧ (¬(CompletelyNormalSpace TopologyByExample.Pseudocircle)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.Pseudocircle)) ∧ (PreconnectedSpace
    TopologyByExample.Pseudocircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Pseudocircle) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.Pseudocircle)) ∧ (LocallyConnectedSpace TopologyByExample.Pseudocircle) ∧
    (LocallyPathConnectedSpace TopologyByExample.Pseudocircle) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Pseudocircle)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Pseudocircle)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Pseudocircle)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.Pseudocircle) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Pseudocircle)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Pseudocircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Pseudocircle)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Pseudocircle)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.Pseudocircle) ∧ (¬(DiscreteTopology
    TopologyByExample.Pseudocircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Pseudocircle)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Pseudocircle)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Pseudocircle) ∧ (CompactSpace TopologyByExample.Pseudocircle) ∧
    (ParacompactSpace TopologyByExample.Pseudocircle) := ⟨fact1052, fact2722, fact2723, fact2724,
    fact2725, fact2727, fact2728, fact1062, fact1064, fact2729, fact1067, fact1071, fact2730,
    fact1116, fact1070, fact2734, fact1082, fact2735, fact1087, fact2736, fact2721, fact2737,
    fact2739, fact1074, fact2733, fact2740, fact2741, fact2692, fact1095, fact2697⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1424 : Core.studyRow (TopologyByExample.Pseudocircle) = (fun i ↦ (948202497 :
    Nat).testBit i.val) :=
  Core.mk_realises 948202497 (dec_true fact1052) (dec_false fact2722) (dec_false fact2723)
    (dec_false fact2724) (dec_false fact2725) (dec_false fact2727) (dec_false fact2728) (dec_false
    fact1062) (dec_false fact1064) (dec_false fact2729) (dec_true fact1067) (dec_true fact1071)
    (dec_false fact2730) (dec_true fact1116) (dec_true fact1070) (dec_false fact2734) (dec_false
    fact1082) (dec_false fact2735) (dec_true fact1087) (dec_false fact2736) (dec_false fact2721)
    (dec_false fact2737) (dec_false fact2739) (dec_true fact1074) (dec_false fact2733) (dec_false
    fact2740) (dec_false fact2741) (dec_true fact2692) (dec_true fact1095) (dec_true fact2697)

/-- Existence of the indicated topological profile. -/
theorem existsRow1424 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948202497 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Pseudocircle), inferInstance, realises1424⟩
-- 100000010011011000100001000111: poset-two-zeros

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1425 : (T0Space TopologyByExample.PosetTwoZeros) ∧ (¬(T1Space
    TopologyByExample.PosetTwoZeros)) ∧ (¬(T2Space TopologyByExample.PosetTwoZeros)) ∧ (¬(T25Space
    TopologyByExample.PosetTwoZeros)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.PosetTwoZeros)) ∧ (¬(RegularSpace TopologyByExample.PosetTwoZeros)) ∧
    (¬(CompletelyRegularSpace TopologyByExample.PosetTwoZeros)) ∧ (NormalSpace
    TopologyByExample.PosetTwoZeros) ∧ (¬(CompletelyNormalSpace TopologyByExample.PosetTwoZeros)) ∧
    (¬(PerfectlyNormalSpace TopologyByExample.PosetTwoZeros)) ∧ (PreconnectedSpace
    TopologyByExample.PosetTwoZeros) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.PosetTwoZeros) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.PosetTwoZeros)) ∧ (LocallyConnectedSpace TopologyByExample.PosetTwoZeros) ∧
    (LocallyPathConnectedSpace TopologyByExample.PosetTwoZeros) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.PosetTwoZeros)) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.PosetTwoZeros)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.PosetTwoZeros)) ∧
    (TopologyByExample.StronglyConnectedSpace TopologyByExample.PosetTwoZeros) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.PosetTwoZeros)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.PosetTwoZeros)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.PosetTwoZeros)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.PosetTwoZeros)) ∧
    (TopologyByExample.ScatteredSpace TopologyByExample.PosetTwoZeros) ∧ (¬(DiscreteTopology
    TopologyByExample.PosetTwoZeros)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.PosetTwoZeros)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.PosetTwoZeros)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.PosetTwoZeros) ∧ (CompactSpace TopologyByExample.PosetTwoZeros) ∧
    (ParacompactSpace TopologyByExample.PosetTwoZeros) := ⟨Shared03.fact1029, Shared03.fact1041,
    Shared03.fact1042, Shared03.fact1046, Shared03.fact1028, Shared03.fact1018, Shared03.fact1019,
    Shared03.fact1037, Shared03.fact1012, Shared03.fact1013, Shared03.fact1022, Shared03.fact1040,
    Shared03.fact1009, Shared03.fact1035, Shared03.fact1036, Shared03.fact1034, Shared03.fact1007,
    Shared03.fact1032, Shared03.fact1021, Shared03.fact1044, Shared03.fact1043, Shared03.fact1045,
    Shared03.fact1048, Shared03.fact1006, Shared03.fact1027, Shared03.fact1014, Shared03.fact1015,
    Shared03.fact1025, Shared03.fact1011, Shared03.fact1038⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1425 : Core.studyRow (TopologyByExample.PosetTwoZeros) = (fun i ↦ (948202625 :
    Nat).testBit i.val) :=
  Core.mk_realises 948202625 (dec_true Shared03.fact1029) (dec_false Shared03.fact1041) (dec_false
    Shared03.fact1042) (dec_false Shared03.fact1046) (dec_false Shared03.fact1028) (dec_false
    Shared03.fact1018) (dec_false Shared03.fact1019) (dec_true Shared03.fact1037) (dec_false
    Shared03.fact1012) (dec_false Shared03.fact1013) (dec_true Shared03.fact1022) (dec_true
    Shared03.fact1040) (dec_false Shared03.fact1009) (dec_true Shared03.fact1035) (dec_true
    Shared03.fact1036) (dec_false Shared03.fact1034) (dec_false Shared03.fact1007) (dec_false
    Shared03.fact1032) (dec_true Shared03.fact1021) (dec_false Shared03.fact1044) (dec_false
    Shared03.fact1043) (dec_false Shared03.fact1045) (dec_false Shared03.fact1048) (dec_true
    Shared03.fact1006) (dec_false Shared03.fact1027) (dec_false Shared03.fact1014) (dec_false
    Shared03.fact1015) (dec_true Shared03.fact1025) (dec_true Shared03.fact1011) (dec_true
    Shared03.fact1038)

/-- Existence of the indicated topological profile. -/
theorem existsRow1425 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (948202625 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PosetTwoZeros), inferInstance, realises1425⟩
-- 111111110000000000011111000111: rational-sequence-compactification

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1434 : (T0Space (OnePoint TopologyByExample.RationalSequence)) ∧ (T1Space (OnePoint
    TopologyByExample.RationalSequence)) ∧ (T2Space (OnePoint TopologyByExample.RationalSequence))
    ∧ (T25Space (OnePoint TopologyByExample.RationalSequence)) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (OnePoint TopologyByExample.RationalSequence)) ∧
    (RegularSpace (OnePoint TopologyByExample.RationalSequence)) ∧ (CompletelyRegularSpace
    (OnePoint TopologyByExample.RationalSequence)) ∧ (NormalSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (¬(CompletelyNormalSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(PerfectlyNormalSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(PreconnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.ArcConnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(LocallyConnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(LocallyPathConnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.BiconnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.HasDispersionPoint (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    (OnePoint TopologyByExample.RationalSequence)) ∧ (TotallyDisconnectedSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (TotallySeparatedSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (ZeroDimensionalSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (TopologyByExample.ScatteredSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (¬(DiscreteTopology (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologicalSpace.MetrizableSpace (OnePoint
    TopologyByExample.RationalSequence))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (OnePoint TopologyByExample.RationalSequence))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (OnePoint TopologyByExample.RationalSequence)) ∧ (CompactSpace (OnePoint
    TopologyByExample.RationalSequence)) ∧ (ParacompactSpace (OnePoint
    TopologyByExample.RationalSequence)) := ⟨fact905, fact910, fact914, fact917, fact921, fact924,
    fact920, fact1147, fact936, fact965, fact2562, fact2564, fact2742, fact952, fact1901, fact2743,
    fact2744, fact2745, fact2535, fact944, fact943, fact1165, fact1164, fact942, fact2561,
    fact2581, fact2583, fact986, fact929, fact1916⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1434 : Core.studyRow (OnePoint TopologyByExample.RationalSequence) = (fun i ↦
    (955777279 : Nat).testBit i.val) :=
  Core.mk_realises 955777279 (dec_true fact905) (dec_true fact910) (dec_true fact914) (dec_true
    fact917) (dec_true fact921) (dec_true fact924) (dec_true fact920) (dec_true fact1147)
    (dec_false fact936) (dec_false fact965) (dec_false fact2562) (dec_false fact2564) (dec_false
    fact2742) (dec_false fact952) (dec_false fact1901) (dec_false fact2743) (dec_false fact2744)
    (dec_false fact2745) (dec_false fact2535) (dec_true fact944) (dec_true fact943) (dec_true
    fact1165) (dec_true fact1164) (dec_true fact942) (dec_false fact2561) (dec_false fact2581)
    (dec_false fact2583) (dec_true fact986) (dec_true fact929) (dec_true fact1916)

/-- Existence of the indicated topological profile. -/
theorem existsRow1434 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (955777279 : Nat).testBit i.val) :=
  ⟨(OnePoint TopologyByExample.RationalSequence), inferInstance, realises1434⟩
-- 111111111110000000000000011111: wedge(unit-interval, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1437 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2746, fact2747, fact2748, fact2749,
    fact2750, fact2751, fact2752, fact2753, fact2754, fact2755, fact2756, fact2757, fact2758,
    fact2759, fact2760, fact2761, fact2762, fact2763, fact2764, fact2765, fact2766, fact2767,
    fact2768, fact2769, fact2770, fact2771, fact2772, fact2773, fact2774, fact2775⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1437 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (1040189439 : Nat).testBit i.val)
    :=
  Core.mk_realises 1040189439 (dec_true fact2746) (dec_true fact2747) (dec_true fact2748) (dec_true
    fact2749) (dec_true fact2750) (dec_true fact2751) (dec_true fact2752) (dec_true fact2753)
    (dec_true fact2754) (dec_true fact2755) (dec_true fact2756) (dec_false fact2757) (dec_false
    fact2758) (dec_false fact2759) (dec_false fact2760) (dec_false fact2761) (dec_false fact2762)
    (dec_false fact2763) (dec_false fact2764) (dec_false fact2765) (dec_false fact2766) (dec_false
    fact2767) (dec_false fact2768) (dec_false fact2769) (dec_false fact2770) (dec_true fact2771)
    (dec_true fact2772) (dec_true fact2773) (dec_true fact2774) (dec_true fact2775)

/-- Existence of the indicated topological profile. -/
theorem existsRow1437 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040189439 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1437⟩
-- 111111111110000000010000011111: pseudo-arc

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1442 : (T0Space TopologyByExample.PseudoArcConstruction.Space) ∧ (T1Space
    TopologyByExample.PseudoArcConstruction.Space) ∧ (T2Space
    TopologyByExample.PseudoArcConstruction.Space) ∧ (T25Space
    TopologyByExample.PseudoArcConstruction.Space) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (RegularSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (CompletelyRegularSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (NormalSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (CompletelyNormalSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (PerfectlyNormalSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (PreconnectedSpace
    TopologyByExample.PseudoArcConstruction.Space) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.PseudoArcConstruction.Space)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.PseudoArcConstruction.Space)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.PseudoArcConstruction.Space)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.PseudoArcConstruction.Space)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.PseudoArcConstruction.Space)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.PseudoArcConstruction.Space)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.PseudoArcConstruction.Space)) ∧
    (¬(DiscreteTopology TopologyByExample.PseudoArcConstruction.Space)) ∧
    (TopologicalSpace.MetrizableSpace TopologyByExample.PseudoArcConstruction.Space) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.PseudoArcConstruction.Space) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.PseudoArcConstruction.Space) ∧
    (CompactSpace TopologyByExample.PseudoArcConstruction.Space) ∧ (ParacompactSpace
    TopologyByExample.PseudoArcConstruction.Space) := ⟨Shared02.fact1055, Shared02.fact1038,
    Shared02.fact1046, Shared02.fact1057, Shared02.fact1036, Shared02.fact1027, Shared02.fact1028,
    Shared02.fact1047, Shared02.fact1026, Shared02.fact1025, Shared02.fact1029, Shared02.fact1050,
    fact2054, Shared02.fact1032, Shared02.fact1043, Shared02.fact1045, Shared02.fact1020,
    Shared02.fact1042, Shared02.fact1054, Shared02.fact1037, Shared02.fact1051, Shared02.fact1056,
    Shared02.fact1058, Shared02.fact1052, Shared02.fact1033, Shared02.fact1022, Shared02.fact1024,
    Shared02.fact1031, Shared02.fact1021, Shared02.fact1048⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1442 : Core.studyRow (TopologyByExample.PseudoArcConstruction.Space) = (fun i ↦
    (1040713727 : Nat).testBit i.val) :=
  Core.mk_realises 1040713727 (dec_true Shared02.fact1055) (dec_true Shared02.fact1038) (dec_true
    Shared02.fact1046) (dec_true Shared02.fact1057) (dec_true Shared02.fact1036) (dec_true
    Shared02.fact1027) (dec_true Shared02.fact1028) (dec_true Shared02.fact1047) (dec_true
    Shared02.fact1026) (dec_true Shared02.fact1025) (dec_true Shared02.fact1029) (dec_false
    Shared02.fact1050) (dec_false fact2054) (dec_false Shared02.fact1032) (dec_false
    Shared02.fact1043) (dec_false Shared02.fact1045) (dec_false Shared02.fact1020) (dec_false
    Shared02.fact1042) (dec_false Shared02.fact1054) (dec_true Shared02.fact1037) (dec_false
    Shared02.fact1051) (dec_false Shared02.fact1056) (dec_false Shared02.fact1058) (dec_false
    Shared02.fact1052) (dec_false Shared02.fact1033) (dec_true Shared02.fact1022) (dec_true
    Shared02.fact1024) (dec_true Shared02.fact1031) (dec_true Shared02.fact1021) (dec_true
    Shared02.fact1048)

/-- Existence of the indicated topological profile. -/
theorem existsRow1442 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040713727 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.PseudoArcConstruction.Space), inferInstance, realises1442⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard12
