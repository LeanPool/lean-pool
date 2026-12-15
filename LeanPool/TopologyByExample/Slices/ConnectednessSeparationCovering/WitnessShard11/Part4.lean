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
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteChains
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
import LeanPool.TopologyByExample.Spaces.HewittCondensedBernsteinCone
import LeanPool.TopologyByExample.Spaces.HewittCondensedComb
import LeanPool.TopologyByExample.Spaces.HewittTelophase
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.NestedInterval
public import LeanPool.TopologyByExample.Spaces.OddEven
public import LeanPool.TopologyByExample.Spaces.OpcHewittCondensations
public import LeanPool.TopologyByExample.Spaces.OpcRationals
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatCantorIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatHewittStar
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCircle
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OpenNatSierpinskiCircle
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.SimpleProducts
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
import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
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
import LeanPool.TopologyByExample.Theorems.TwinPoints
import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact
public import LeanPool.TopologyByExample.Theorems.UniformCone
import LeanPool.TopologyByExample.Theorems.WithTopology
import LeanPool.TopologyByExample.Theorems.ZeroSetCompactness
import LeanPool.TopologyByExample.Theorems.ZeroSets
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard11.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness726 : (T0Space TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(T2Space
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(T25Space
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(RegularSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (NormalSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (CompletelyNormalSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailSierpinskiCircle)) := ⟨fact1035, fact1040, fact1043, fact1044,
    fact1048, fact1049, fact1051, fact1053, fact1052, fact1055, fact1057, fact1056, fact1058,
    fact1059, fact1041, fact1042, fact1046, fact1060, fact1045, fact1062, fact1063, fact1064,
    fact1067, fact1068, fact1061, fact1069, fact1070, fact1072, fact1037, fact1066⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises726 : Core.studyRow (TopologyByExample.OmegaOneTailSierpinskiCircle) = (fun i ↦
    (134512001 : Nat).testBit i.val) :=
  Core.mk_realises 134512001 (dec_true fact1035) (dec_false fact1040) (dec_false fact1043)
    (dec_false fact1044) (dec_false fact1048) (dec_false fact1049) (dec_false fact1051) (dec_true
    fact1053) (dec_true fact1052) (dec_false fact1055) (dec_true fact1057) (dec_true fact1056)
    (dec_true fact1058) (dec_true fact1059) (dec_true fact1041) (dec_false fact1042) (dec_false
    fact1046) (dec_false fact1060) (dec_true fact1045) (dec_false fact1062) (dec_false fact1063)
    (dec_false fact1064) (dec_false fact1067) (dec_false fact1068) (dec_false fact1061) (dec_false
    fact1069) (dec_false fact1070) (dec_true fact1072) (dec_false fact1037) (dec_false fact1066)

/-- Existence of the indicated topological profile. -/
theorem existsRow726 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134512001 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailSierpinskiCircle), inferInstance, realises726⟩
-- 100000011000000000000001000100: sum(omega-one-tail-omega-one, omega-one-tail-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness846 : (T0Space ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(T1Space
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(T2Space ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(T25Space
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(CompletelyRegularSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (CompletelyNormalSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(PreconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)))) :=
    ⟨fact1073, fact1074, fact1075, fact1076, fact1077, fact1078, fact1079, fact1082, fact1083,
    fact1084, fact1086, fact1087, fact1088, fact1089, fact1090, fact1092, fact1093, fact1094,
    fact1095, fact1096, fact1097, fact1098, fact1099, fact1100, fact1101, fact1102, fact1103,
    fact1104, fact1105, fact1106⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises846 : Core.studyRow ((TopologyByExample.OmegaOneTailOmegaOne) ⊕
    (TopologyByExample.OmegaOneTailOmegaOne)) = (fun i ↦ (142606721 : Nat).testBit i.val) :=
  Core.mk_realises 142606721 (dec_true fact1073) (dec_false fact1074) (dec_false fact1075)
    (dec_false fact1076) (dec_false fact1077) (dec_false fact1078) (dec_false fact1079) (dec_true
    fact1082) (dec_true fact1083) (dec_false fact1084) (dec_false fact1086) (dec_false fact1087)
    (dec_false fact1088) (dec_false fact1089) (dec_false fact1090) (dec_false fact1092) (dec_false
    fact1093) (dec_false fact1094) (dec_false fact1095) (dec_false fact1096) (dec_false fact1097)
    (dec_false fact1098) (dec_false fact1099) (dec_true fact1100) (dec_false fact1101) (dec_false
    fact1102) (dec_false fact1103) (dec_true fact1104) (dec_false fact1105) (dec_false fact1106)

/-- Existence of the indicated topological profile. -/
theorem existsRow846 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142606721 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailOmegaOne) ⊕ (TopologyByExample.OmegaOneTailOmegaOne)),
    inferInstance, realises846⟩
-- 100000010011000000100001000100: product(omega-one-tail-omega-one, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness856 : (T0Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(RegularSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (PreconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(LocallyPathConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TotallyDisconnectedSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(ZeroDimensionalSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.ScatteredSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(DiscreteTopology ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros))) ∧
    (¬(CompactSpace ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ParacompactSpace
    ((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)))) := ⟨fact1107,
    fact1108, fact1109, fact1110, fact1111, fact1112, fact1113, fact1115, fact1116, fact1117,
    fact1118, fact1119, fact1123, fact1124, fact1125, fact1126, fact1127, fact1128, fact1129,
    fact1130, fact1131, fact1132, fact1133, fact1120, fact1121, fact1134, fact1135, fact1136,
    fact1137, fact1138⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises856 : Core.studyRow ((TopologyByExample.OmegaOneTailOmegaOne) ×
    (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (142871681 : Nat).testBit i.val) :=
  Core.mk_realises 142871681 (dec_true fact1107) (dec_false fact1108) (dec_false fact1109)
    (dec_false fact1110) (dec_false fact1111) (dec_false fact1112) (dec_false fact1113) (dec_true
    fact1115) (dec_false fact1116) (dec_false fact1117) (dec_true fact1118) (dec_true fact1119)
    (dec_false fact1123) (dec_false fact1124) (dec_false fact1125) (dec_false fact1126) (dec_false
    fact1127) (dec_false fact1128) (dec_true fact1129) (dec_false fact1130) (dec_false fact1131)
    (dec_false fact1132) (dec_false fact1133) (dec_true fact1120) (dec_false fact1121) (dec_false
    fact1134) (dec_false fact1135) (dec_true fact1136) (dec_false fact1137) (dec_false fact1138)

/-- Existence of the indicated topological profile. -/
theorem existsRow856 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142871681 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OmegaOneTailOmegaOne) × (TopologyByExample.PosetTwoZeros)), inferInstance,
    realises856⟩
-- 100000011011000000100001000100: omega-one-tail-omega-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness857 : (T0Space TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(T1Space
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(T2Space TopologyByExample.OmegaOneTailOmegaOne))
    ∧ (¬(T25Space TopologyByExample.OmegaOneTailOmegaOne)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OmegaOneTailOmegaOne)) ∧
    (¬(RegularSpace TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (NormalSpace TopologyByExample.OmegaOneTailOmegaOne)
    ∧ (CompletelyNormalSpace TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (PreconnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (TopologyByExample.ScatteredSpace
    TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(DiscreteTopology
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OmegaOneTailOmegaOne) ∧ (¬(CompactSpace
    TopologyByExample.OmegaOneTailOmegaOne)) ∧ (¬(ParacompactSpace
    TopologyByExample.OmegaOneTailOmegaOne)) := ⟨Shared02.fact702, Shared02.fact704,
    Shared02.fact705, Shared02.fact709, Shared02.fact695, Shared02.fact700, Shared02.fact687,
    fact1081, fact1080, Shared02.fact699, Shared02.fact689, Shared02.fact688, fact1139,
    Shared02.fact692, Shared02.fact697, fact1091, Shared02.fact678, fact1140, Shared02.fact685,
    Shared02.fact707, Shared02.fact706, Shared02.fact708, Shared02.fact710, Shared02.fact701,
    Shared02.fact693, Shared02.fact682, Shared02.fact683, Shared02.fact691, Shared02.fact679,
    Shared02.fact681⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises857 : Core.studyRow (TopologyByExample.OmegaOneTailOmegaOne) = (fun i ↦ (142871937
    : Nat).testBit i.val) :=
  Core.mk_realises 142871937 (dec_true Shared02.fact702) (dec_false Shared02.fact704) (dec_false
    Shared02.fact705) (dec_false Shared02.fact709) (dec_false Shared02.fact695) (dec_false
    Shared02.fact700) (dec_false Shared02.fact687) (dec_true fact1081) (dec_true fact1080)
    (dec_false Shared02.fact699) (dec_true Shared02.fact689) (dec_true Shared02.fact688) (dec_false
    fact1139) (dec_false Shared02.fact692) (dec_false Shared02.fact697) (dec_false fact1091)
    (dec_false Shared02.fact678) (dec_false fact1140) (dec_true Shared02.fact685) (dec_false
    Shared02.fact707) (dec_false Shared02.fact706) (dec_false Shared02.fact708) (dec_false
    Shared02.fact710) (dec_true Shared02.fact701) (dec_false Shared02.fact693) (dec_false
    Shared02.fact682) (dec_false Shared02.fact683) (dec_true Shared02.fact691) (dec_false
    Shared02.fact679) (dec_false Shared02.fact681)

/-- Existence of the indicated topological profile. -/
theorem existsRow857 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142871937 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OmegaOneTailOmegaOne), inferInstance, realises857⟩
-- 100000010011011000100001000100: closed-extension(omega-one-tail-omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness862 : (T0Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(T1Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(T2Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(T25Space (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (NormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne))) ∧ (¬(CompactSpace (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)))) ∧ (¬(ParacompactSpace
    (TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)))) := ⟨fact1141,
    fact1142, fact1143, fact1144, fact1145, fact1146, fact1147, fact1149, fact1153, fact1154,
    fact1156, fact1155, fact1157, fact1159, fact1158, fact1160, fact1161, fact1162, fact1163,
    fact1164, fact1165, fact1166, fact1167, fact1168, fact1169, fact1170, fact1171, fact1174,
    fact1175, fact1176⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises862 : Core.studyRow (TopologyByExample.ClosedExtension
    (TopologyByExample.OmegaOneTailOmegaOne)) = (fun i ↦ (142896257 : Nat).testBit i.val) :=
  Core.mk_realises 142896257 (dec_true fact1141) (dec_false fact1142) (dec_false fact1143)
    (dec_false fact1144) (dec_false fact1145) (dec_false fact1146) (dec_false fact1147) (dec_true
    fact1149) (dec_false fact1153) (dec_false fact1154) (dec_true fact1156) (dec_true fact1155)
    (dec_false fact1157) (dec_true fact1159) (dec_true fact1158) (dec_false fact1160) (dec_false
    fact1161) (dec_false fact1162) (dec_true fact1163) (dec_false fact1164) (dec_false fact1165)
    (dec_false fact1166) (dec_false fact1167) (dec_true fact1168) (dec_false fact1169) (dec_false
    fact1170) (dec_false fact1171) (dec_true fact1174) (dec_false fact1175) (dec_false fact1176)

/-- Existence of the indicated topological profile. -/
theorem existsRow862 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142896257 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (TopologyByExample.OmegaOneTailOmegaOne)), inferInstance,
    realises862⟩
-- 000000000000000000000000000101: product(odd-even, opc-rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness882 : (¬(T0Space ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(T1Space ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(T2Space ((ℕ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(T25Space ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(RegularSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(CompletelyRegularSpace ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(NormalSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(CompletelyNormalSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(PreconnectedSpace ((ℕ
    × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(LocallyConnectedSpace ((ℕ × WithTopology Bool ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ))))
    ∧ (¬(TotallyDisconnectedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧
    (¬(TotallySeparatedSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (¬(DiscreteTopology ((ℕ × WithTopology Bool ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint
    ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint
    ℚ))) ∧ (¬(CompactSpace ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)))) ∧ (ParacompactSpace ((ℕ ×
    WithTopology Bool ⊤) × (OnePoint ℚ))) := ⟨fact1179, fact1180, fact1181, fact1182, fact1183,
    fact1184, fact1185, fact1186, fact1187, fact1188, fact1189, fact1190, fact1191, fact1192,
    fact1193, fact1194, fact1195, fact1196, fact1197, fact1198, fact1199, fact1200, fact1201,
    fact1202, fact1203, fact1204, fact1205, fact1206, fact1207, fact1208⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises882 : Core.studyRow ((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)) = (fun i ↦
    (671088640 : Nat).testBit i.val) :=
  Core.mk_realises 671088640 (dec_false fact1179) (dec_false fact1180) (dec_false fact1181)
    (dec_false fact1182) (dec_false fact1183) (dec_false fact1184) (dec_false fact1185) (dec_false
    fact1186) (dec_false fact1187) (dec_false fact1188) (dec_false fact1189) (dec_false fact1190)
    (dec_false fact1191) (dec_false fact1192) (dec_false fact1193) (dec_false fact1194) (dec_false
    fact1195) (dec_false fact1196) (dec_false fact1197) (dec_false fact1198) (dec_false fact1199)
    (dec_false fact1200) (dec_false fact1201) (dec_false fact1202) (dec_false fact1203) (dec_false
    fact1204) (dec_false fact1205) (dec_true fact1206) (dec_false fact1207) (dec_true fact1208)

/-- Existence of the indicated topological profile. -/
theorem existsRow882 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671088640 : Nat).testBit i.val) :=
  ⟨((ℕ × WithTopology Bool ⊤) × (OnePoint ℚ)), inferInstance, realises882⟩
-- 110000000010000000000000000101: product(opc-rationals, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness897 : (T0Space ((OnePoint ℚ) × (TopologyByExample.Butterfly))) ∧ (T1Space
    ((OnePoint ℚ) × (TopologyByExample.Butterfly))) ∧ (¬(T2Space ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(T25Space ((OnePoint ℚ) × (TopologyByExample.Butterfly))))
    ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(RegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(CompletelyRegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(NormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(CompletelyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(LocallyConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint ℚ)
    × (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint
    ℚ) × (TopologyByExample.Butterfly)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint
    ℚ) × (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    ℚ) × (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.Butterfly))) := ⟨fact1209, fact1210, fact1212, fact1213, fact1214, fact1215,
    fact1216, fact1217, fact1218, fact1219, fact1220, fact1221, fact1222, fact1223, fact1224,
    fact1225, fact1227, fact1228, fact1229, fact1230, fact1231, fact1232, fact1233, fact1234,
    fact1235, fact1236, fact1237, fact1238, fact1239, fact1240⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises897 : Core.studyRow ((OnePoint ℚ) × (TopologyByExample.Butterfly)) = (fun i ↦
    (671089667 : Nat).testBit i.val) :=
  Core.mk_realises 671089667 (dec_true fact1209) (dec_true fact1210) (dec_false fact1212)
    (dec_false fact1213) (dec_false fact1214) (dec_false fact1215) (dec_false fact1216) (dec_false
    fact1217) (dec_false fact1218) (dec_false fact1219) (dec_true fact1220) (dec_false fact1221)
    (dec_false fact1222) (dec_false fact1223) (dec_false fact1224) (dec_false fact1225) (dec_false
    fact1227) (dec_false fact1228) (dec_false fact1229) (dec_false fact1230) (dec_false fact1231)
    (dec_false fact1232) (dec_false fact1233) (dec_false fact1234) (dec_false fact1235) (dec_false
    fact1236) (dec_false fact1237) (dec_true fact1238) (dec_false fact1239) (dec_true fact1240)

/-- Existence of the indicated topological profile. -/
theorem existsRow897 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089667 : Nat).testBit i.val) :=
  ⟨((OnePoint ℚ) × (TopologyByExample.Butterfly)), inferInstance, realises897⟩
-- 110000000000011000000000000101: sum(real-line, opc-hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness982 : (T0Space ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (T1Space
    ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(T2Space ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(T25Space ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(RegularSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(NormalSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PreconnectedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle))))
    ∧ (LocallyConnectedSpace ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (LocallyPathConnectedSpace ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ)
    ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallySeparatedSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(CompactSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (ParacompactSpace ((ℝ) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) := ⟨fact1241, fact1242, fact1243, fact1244,
    fact1245, fact1246, fact1247, fact1248, fact1249, fact1250, fact1253, fact1254, fact1255,
    fact1256, fact1257, fact1258, fact1259, fact1261, fact1262, fact1260, fact1263, fact1264,
    fact1265, fact1266, fact1267, fact1268, fact1269, fact1270, fact1271, fact1272⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises982 : Core.studyRow ((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)) = (fun
    i ↦ (671113219 : Nat).testBit i.val) :=
  Core.mk_realises 671113219 (dec_true fact1241) (dec_true fact1242) (dec_false fact1243)
    (dec_false fact1244) (dec_false fact1245) (dec_false fact1246) (dec_false fact1247) (dec_false
    fact1248) (dec_false fact1249) (dec_false fact1250) (dec_false fact1253) (dec_false fact1254)
    (dec_false fact1255) (dec_true fact1256) (dec_true fact1257) (dec_false fact1258) (dec_false
    fact1259) (dec_false fact1261) (dec_false fact1262) (dec_false fact1260) (dec_false fact1263)
    (dec_false fact1264) (dec_false fact1265) (dec_false fact1266) (dec_false fact1267) (dec_false
    fact1268) (dec_false fact1269) (dec_true fact1270) (dec_false fact1271) (dec_true fact1272)

/-- Existence of the indicated topological profile. -/
theorem existsRow982 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671113219 : Nat).testBit i.val) :=
  ⟨((ℝ) ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)), inferInstance, realises982⟩
-- 110000000011111000000000000101: wedge(real-line, opc-hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1002 : (T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle))) := ⟨fact1273, fact1274, fact1275, fact1276,
    fact1277, fact1278, fact1279, fact1280, fact1281, fact1282, fact1283, fact1284, fact1285,
    fact1286, fact1287, fact1288, fact1290, fact1291, fact1292, fact1293, fact1294, fact1295,
    fact1296, fact1297, fact1298, fact1299, fact1300, fact1301, fact1302, fact1303⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1002 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.OpcHewittStarDoubledCircle)) = (fun i ↦ (671120387 : Nat).testBit i.val) :=
  Core.mk_realises 671120387 (dec_true fact1273) (dec_true fact1274) (dec_false fact1275)
    (dec_false fact1276) (dec_false fact1277) (dec_false fact1278) (dec_false fact1279) (dec_false
    fact1280) (dec_false fact1281) (dec_false fact1282) (dec_true fact1283) (dec_true fact1284)
    (dec_true fact1285) (dec_true fact1286) (dec_true fact1287) (dec_false fact1288) (dec_false
    fact1290) (dec_false fact1291) (dec_false fact1292) (dec_false fact1293) (dec_false fact1294)
    (dec_false fact1295) (dec_false fact1296) (dec_false fact1297) (dec_false fact1298) (dec_false
    fact1299) (dec_false fact1300) (dec_true fact1301) (dec_false fact1302) (dec_true fact1303)

/-- Existence of the indicated topological profile. -/
theorem existsRow1002 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671120387 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.OpcHewittStarDoubledCircle)),
    inferInstance, realises1002⟩
-- 000000000000011100000000000101: sum(double-pointed-reals, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1010 : (¬(T0Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T1Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))))
    ∧ (¬(PreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))))
    ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    ((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.LocallyArcConnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace ((ℝ × WithTopology
    Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace ((ℝ
    × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (ParacompactSpace ((ℝ ×
    WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval))) := ⟨fact1304, fact1305,
    fact1306, fact1307, fact1308, fact1309, fact1310, fact1311, fact1312, fact1313, fact1315,
    fact1316, fact1317, fact1318, fact1319, fact1320, fact1321, fact1323, fact1324, fact1325,
    fact1326, fact1327, fact1328, fact1329, fact1330, fact1331, fact1332, fact1333, fact1334,
    fact1335⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1010 : Core.studyRow ((ℝ × WithTopology Bool ⊤) ⊕
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (671145984 : Nat).testBit i.val) :=
  Core.mk_realises 671145984 (dec_false fact1304) (dec_false fact1305) (dec_false fact1306)
    (dec_false fact1307) (dec_false fact1308) (dec_false fact1309) (dec_false fact1310) (dec_false
    fact1311) (dec_false fact1312) (dec_false fact1313) (dec_false fact1315) (dec_false fact1316)
    (dec_false fact1317) (dec_true fact1318) (dec_true fact1319) (dec_true fact1320) (dec_false
    fact1321) (dec_false fact1323) (dec_false fact1324) (dec_false fact1325) (dec_false fact1326)
    (dec_false fact1327) (dec_false fact1328) (dec_false fact1329) (dec_false fact1330) (dec_false
    fact1331) (dec_false fact1332) (dec_true fact1333) (dec_false fact1334) (dec_true fact1335)

/-- Existence of the indicated topological profile. -/
theorem existsRow1010 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671145984 : Nat).testBit i.val) :=
  ⟨((ℝ × WithTopology Bool ⊤) ⊕ (TopologyByExample.OverlappingInterval)), inferInstance,
    realises1010⟩
-- 000000000011000000100000000101: wedge( khalimsky-line, open-extension(
--   omega-one-tail-novak-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1045 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete)))) :=
    ⟨fact1338, fact1339, fact1340, fact1341, fact1342, fact1343, fact1344, fact1345, fact1346,
    fact1347, fact1349, fact1351, fact1352, fact1354, fact1356, fact1357, fact1358, fact1360,
    fact1362, fact1363, fact1364, fact1365, fact1366, fact1368, fact1369, fact1370, fact1371,
    fact1374, fact1375, fact1377⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1045 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailNovakIndiscrete))) = (fun i ↦ (671353856 : Nat).testBit i.val)
    :=
  Core.mk_realises 671353856 (dec_false fact1338) (dec_false fact1339) (dec_false fact1340)
    (dec_false fact1341) (dec_false fact1342) (dec_false fact1343) (dec_false fact1344) (dec_false
    fact1345) (dec_false fact1346) (dec_false fact1347) (dec_true fact1349) (dec_true fact1351)
    (dec_false fact1352) (dec_false fact1354) (dec_false fact1356) (dec_false fact1357) (dec_false
    fact1358) (dec_false fact1360) (dec_true fact1362) (dec_false fact1363) (dec_false fact1364)
    (dec_false fact1365) (dec_false fact1366) (dec_false fact1368) (dec_false fact1369) (dec_false
    fact1370) (dec_false fact1371) (dec_true fact1374) (dec_false fact1375) (dec_true fact1377)

/-- Existence of the indicated topological profile. -/
theorem existsRow1045 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671353856 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailNovakIndiscrete))),
    inferInstance, realises1045⟩
-- 110000000011000000100000000101: wedge( opc-hewitt-telophase, wedge( opc-hewitt-condensed-comb,
--   cofinite-real-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1047 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain)))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain)))) := ⟨fact1382, fact1385, fact1387, fact1389, fact1391,
    fact1393, fact1395, fact1397, fact1399, fact1401, fact1405, fact1410, fact1412, fact1414,
    fact1416, fact1419, fact1425, fact1426, fact1428, fact1430, fact1432, fact1434, fact1436,
    fact1438, fact1440, fact1442, fact1444, fact1450, fact1452, fact1455⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1047 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.CofiniteRealChain))) = (fun i ↦
    (671353859 : Nat).testBit i.val) :=
  Core.mk_realises 671353859 (dec_true fact1382) (dec_true fact1385) (dec_false fact1387)
    (dec_false fact1389) (dec_false fact1391) (dec_false fact1393) (dec_false fact1395) (dec_false
    fact1397) (dec_false fact1399) (dec_false fact1401) (dec_true fact1405) (dec_true fact1410)
    (dec_false fact1412) (dec_false fact1414) (dec_false fact1416) (dec_false fact1419) (dec_false
    fact1425) (dec_false fact1426) (dec_true fact1428) (dec_false fact1430) (dec_false fact1432)
    (dec_false fact1434) (dec_false fact1436) (dec_false fact1438) (dec_false fact1440) (dec_false
    fact1442) (dec_false fact1444) (dec_true fact1450) (dec_false fact1452) (dec_true fact1455)

/-- Existence of the indicated topological profile. -/
theorem existsRow1047 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671353859 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.CofiniteRealChain))), inferInstance, realises1047⟩
-- 000000000011100000100000000101: wedge( wedge( cofinite-real-chain, opc-hewitt-condensed-comb),
--   open-extension( double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1048 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤)))) := ⟨fact1457, fact1458, fact1459, fact1460, fact1461, fact1462, fact1463, fact1465,
    fact1467, fact1468, fact1470, fact1472, fact1474, fact1476, fact1478, fact1480, fact1481,
    fact1484, fact1487, fact1488, fact1489, fact1490, fact1491, fact1492, fact1493, fact1494,
    fact1495, fact1497, fact1499, fact1501⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1048 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)) (TopologyByExample.OpenExtension (ℝ × WithTopology
    Bool ⊤))) = (fun i ↦ (671357952 : Nat).testBit i.val) :=
  Core.mk_realises 671357952 (dec_false fact1457) (dec_false fact1458) (dec_false fact1459)
    (dec_false fact1460) (dec_false fact1461) (dec_false fact1462) (dec_false fact1463) (dec_false
    fact1465) (dec_false fact1467) (dec_false fact1468) (dec_true fact1470) (dec_true fact1472)
    (dec_true fact1474) (dec_false fact1476) (dec_false fact1478) (dec_false fact1480) (dec_false
    fact1481) (dec_false fact1484) (dec_true fact1487) (dec_false fact1488) (dec_false fact1489)
    (dec_false fact1490) (dec_false fact1491) (dec_false fact1492) (dec_false fact1493) (dec_false
    fact1494) (dec_false fact1495) (dec_true fact1497) (dec_false fact1499) (dec_true fact1501)

/-- Existence of the indicated topological profile. -/
theorem existsRow1048 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671357952 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1048⟩
-- 110000000011100000100000000101: wedge(cofinite-real-chain, opc-hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1050 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb))) := ⟨fact1502, fact1503, fact1504, fact1505,
    fact1506, fact1507, fact1508, fact1464, fact1466, fact1509, fact1469, fact1471, fact1473,
    fact1475, fact1477, fact1479, fact1510, fact1511, fact1485, fact1512, fact1513, fact1514,
    fact1515, fact1516, fact1517, fact1518, fact1519, fact1496, fact1498, fact1500⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1050 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedComb)) = (fun i ↦
    (671357955 : Nat).testBit i.val) :=
  Core.mk_realises 671357955 (dec_true fact1502) (dec_true fact1503) (dec_false fact1504)
    (dec_false fact1505) (dec_false fact1506) (dec_false fact1507) (dec_false fact1508) (dec_false
    fact1464) (dec_false fact1466) (dec_false fact1509) (dec_true fact1469) (dec_true fact1471)
    (dec_true fact1473) (dec_false fact1475) (dec_false fact1477) (dec_false fact1479) (dec_false
    fact1510) (dec_false fact1511) (dec_true fact1485) (dec_false fact1512) (dec_false fact1513)
    (dec_false fact1514) (dec_false fact1515) (dec_false fact1516) (dec_false fact1517) (dec_false
    fact1518) (dec_false fact1519) (dec_true fact1496) (dec_false fact1498) (dec_true fact1500)

/-- Existence of the indicated topological profile. -/
theorem existsRow1050 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671357955 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedComb)), inferInstance, realises1050⟩
-- 000000000011010000100000000101: wedge( khalimsky-line, open-extension(
--   omega-one-tail-kirch-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1054 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete)))) :=
    ⟨fact1522, fact1523, fact1524, fact1525, fact1526, fact1527, fact1528, fact1529, fact1530,
    fact1531, fact1533, fact1535, fact1536, fact1538, fact1540, fact1541, fact1542, fact1543,
    fact1545, fact1546, fact1547, fact1548, fact1549, fact1551, fact1552, fact1553, fact1554,
    fact1557, fact1558, fact1560⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1054 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailKirchIndiscrete))) = (fun i ↦ (671362048 : Nat).testBit i.val)
    :=
  Core.mk_realises 671362048 (dec_false fact1522) (dec_false fact1523) (dec_false fact1524)
    (dec_false fact1525) (dec_false fact1526) (dec_false fact1527) (dec_false fact1528) (dec_false
    fact1529) (dec_false fact1530) (dec_false fact1531) (dec_true fact1533) (dec_true fact1535)
    (dec_false fact1536) (dec_true fact1538) (dec_false fact1540) (dec_false fact1541) (dec_false
    fact1542) (dec_false fact1543) (dec_true fact1545) (dec_false fact1546) (dec_false fact1547)
    (dec_false fact1548) (dec_false fact1549) (dec_false fact1551) (dec_false fact1552) (dec_false
    fact1553) (dec_false fact1554) (dec_true fact1557) (dec_false fact1558) (dec_true fact1560)

/-- Existence of the indicated topological profile. -/
theorem existsRow1054 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671362048 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailKirchIndiscrete))),
    inferInstance, realises1054⟩
-- 110000000011010000100000000101: wedge( opc-hewitt-telophase, wedge(
--   opc-hewitt-condensed-bernstein-cone, cofinite-real-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1056 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain)))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain)))) := ⟨fact1564, fact1567, fact1568, fact1569, fact1570,
    fact1571, fact1572, fact1573, fact1574, fact1575, fact1577, fact1579, fact1580, fact1583,
    fact1585, fact1588, fact1593, fact1594, fact1596, fact1597, fact1598, fact1599, fact1600,
    fact1601, fact1602, fact1603, fact1604, fact1606, fact1608, fact1610⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1056 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.CofiniteRealChain))) =
    (fun i ↦ (671362051 : Nat).testBit i.val) :=
  Core.mk_realises 671362051 (dec_true fact1564) (dec_true fact1567) (dec_false fact1568)
    (dec_false fact1569) (dec_false fact1570) (dec_false fact1571) (dec_false fact1572) (dec_false
    fact1573) (dec_false fact1574) (dec_false fact1575) (dec_true fact1577) (dec_true fact1579)
    (dec_false fact1580) (dec_true fact1583) (dec_false fact1585) (dec_false fact1588) (dec_false
    fact1593) (dec_false fact1594) (dec_true fact1596) (dec_false fact1597) (dec_false fact1598)
    (dec_false fact1599) (dec_false fact1600) (dec_false fact1601) (dec_false fact1602) (dec_false
    fact1603) (dec_false fact1604) (dec_true fact1606) (dec_false fact1608) (dec_true fact1610)

/-- Existence of the indicated topological profile. -/
theorem existsRow1056 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671362051 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.CofiniteRealChain))), inferInstance, realises1056⟩
-- 000000000011110000100000000101: wedge( wedge( cofinite-real-chain,
--   opc-hewitt-condensed-bernstein-cone), open-extension( double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1057 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) := ⟨fact1612, fact1613, fact1614, fact1615, fact1616, fact1617,
    fact1618, fact1620, fact1622, fact1623, fact1625, fact1627, fact1629, fact1631, fact1633,
    fact1635, fact1636, fact1637, fact1639, fact1640, fact1641, fact1642, fact1643, fact1644,
    fact1645, fact1646, fact1647, fact1649, fact1651, fact1653⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1057 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))) = (fun i ↦ (671366144 : Nat).testBit i.val) :=
  Core.mk_realises 671366144 (dec_false fact1612) (dec_false fact1613) (dec_false fact1614)
    (dec_false fact1615) (dec_false fact1616) (dec_false fact1617) (dec_false fact1618) (dec_false
    fact1620) (dec_false fact1622) (dec_false fact1623) (dec_true fact1625) (dec_true fact1627)
    (dec_true fact1629) (dec_true fact1631) (dec_false fact1633) (dec_false fact1635) (dec_false
    fact1636) (dec_false fact1637) (dec_true fact1639) (dec_false fact1640) (dec_false fact1641)
    (dec_false fact1642) (dec_false fact1643) (dec_false fact1644) (dec_false fact1645) (dec_false
    fact1646) (dec_false fact1647) (dec_true fact1649) (dec_false fact1651) (dec_true fact1653)

/-- Existence of the indicated topological profile. -/
theorem existsRow1057 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671366144 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1057⟩
-- 100000000011110000100000000101: wedge( wedge( cofinite-real-chain,
--   opc-hewitt-condensed-bernstein-cone), overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1058 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval)))
    ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval))))
    ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval))))
    ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval))))
    ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval))))
    ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval))) := ⟨fact1655, fact1656, fact1657, fact1658, fact1659,
    fact1660, fact1661, fact1662, fact1663, fact1664, fact1665, fact1666, fact1667, fact1668,
    fact1669, fact1670, fact1672, fact1671, fact1673, fact1674, fact1675, fact1676, fact1677,
    fact1678, fact1679, fact1680, fact1681, fact1682, fact1683, fact1684⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1058 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) (TopologyByExample.OverlappingInterval)) =
    (fun i ↦ (671366145 : Nat).testBit i.val) :=
  Core.mk_realises 671366145 (dec_true fact1655) (dec_false fact1656) (dec_false fact1657)
    (dec_false fact1658) (dec_false fact1659) (dec_false fact1660) (dec_false fact1661) (dec_false
    fact1662) (dec_false fact1663) (dec_false fact1664) (dec_true fact1665) (dec_true fact1666)
    (dec_true fact1667) (dec_true fact1668) (dec_false fact1669) (dec_false fact1670) (dec_false
    fact1672) (dec_false fact1671) (dec_true fact1673) (dec_false fact1674) (dec_false fact1675)
    (dec_false fact1676) (dec_false fact1677) (dec_false fact1678) (dec_false fact1679) (dec_false
    fact1680) (dec_false fact1681) (dec_true fact1682) (dec_false fact1683) (dec_true fact1684)

/-- Existence of the indicated topological profile. -/
theorem existsRow1058 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671366145 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1058⟩
-- 110000000011110000100000000101: wedge(cofinite-real-chain, opc-hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1059 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) := ⟨fact1654, fact1685, fact1686,
    fact1687, fact1688, fact1689, fact1690, fact1619, fact1621, fact1691, fact1624, fact1626,
    fact1628, fact1630, fact1632, fact1634, fact1693, fact1694, fact1638, fact1695, fact1696,
    fact1697, fact1698, fact1699, fact1700, fact1701, fact1702, fact1648, fact1650, fact1652⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1059 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittCondensedBernsteinCone)) =
    (fun i ↦ (671366147 : Nat).testBit i.val) :=
  Core.mk_realises 671366147 (dec_true fact1654) (dec_true fact1685) (dec_false fact1686)
    (dec_false fact1687) (dec_false fact1688) (dec_false fact1689) (dec_false fact1690) (dec_false
    fact1619) (dec_false fact1621) (dec_false fact1691) (dec_true fact1624) (dec_true fact1626)
    (dec_true fact1628) (dec_true fact1630) (dec_false fact1632) (dec_false fact1634) (dec_false
    fact1693) (dec_false fact1694) (dec_true fact1638) (dec_false fact1695) (dec_false fact1696)
    (dec_false fact1697) (dec_false fact1698) (dec_false fact1699) (dec_false fact1700) (dec_false
    fact1701) (dec_false fact1702) (dec_true fact1648) (dec_false fact1650) (dec_true fact1652)

/-- Existence of the indicated topological profile. -/
theorem existsRow1059 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671366147 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittCondensedBernsteinCone)), inferInstance, realises1059⟩
-- 100000000011011000100000000101: wedge(khalimsky-line, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1061 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval))) := ⟨fact1703, fact1704, fact1705, fact1706, fact1707,
    fact1708, fact1709, fact1710, fact1711, fact1712, fact1713, fact1714, fact1715, fact1716,
    fact1717, fact1718, fact1725, fact1724, fact1726, fact1727, fact1728, fact1729, fact1730,
    fact1731, fact1732, fact1733, fact1734, fact1735, fact1736, fact1719⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1061 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.KhalimskyLine) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (671378433 : Nat).testBit i.val) :=
  Core.mk_realises 671378433 (dec_true fact1703) (dec_false fact1704) (dec_false fact1705)
    (dec_false fact1706) (dec_false fact1707) (dec_false fact1708) (dec_false fact1709) (dec_false
    fact1710) (dec_false fact1711) (dec_false fact1712) (dec_true fact1713) (dec_true fact1714)
    (dec_false fact1715) (dec_true fact1716) (dec_true fact1717) (dec_false fact1718) (dec_false
    fact1725) (dec_false fact1724) (dec_true fact1726) (dec_false fact1727) (dec_false fact1728)
    (dec_false fact1729) (dec_false fact1730) (dec_false fact1731) (dec_false fact1732) (dec_false
    fact1733) (dec_false fact1734) (dec_true fact1735) (dec_false fact1736) (dec_true fact1719)

/-- Existence of the indicated topological profile. -/
theorem existsRow1061 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671378433 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.KhalimskyLine)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1061⟩
-- 110000000011011000100000000101: wedge( opc-hewitt-telophase, wedge(
--   opc-hewitt-star-doubled-circle, cofinite-real-chain))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1062 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain)))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain)))) := ⟨fact1739, fact1741, fact1742, fact1743, fact1744,
    fact1745, fact1746, fact1747, fact1748, fact1749, fact1751, fact1753, fact1754, fact1756,
    fact1758, fact1760, fact1764, fact1765, fact1767, fact1768, fact1769, fact1770, fact1771,
    fact1772, fact1773, fact1774, fact1775, fact1777, fact1779, fact1781⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1062 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.CofiniteRealChain))) = (fun i
    ↦ (671378435 : Nat).testBit i.val) :=
  Core.mk_realises 671378435 (dec_true fact1739) (dec_true fact1741) (dec_false fact1742)
    (dec_false fact1743) (dec_false fact1744) (dec_false fact1745) (dec_false fact1746) (dec_false
    fact1747) (dec_false fact1748) (dec_false fact1749) (dec_true fact1751) (dec_true fact1753)
    (dec_false fact1754) (dec_true fact1756) (dec_true fact1758) (dec_false fact1760) (dec_false
    fact1764) (dec_false fact1765) (dec_true fact1767) (dec_false fact1768) (dec_false fact1769)
    (dec_false fact1770) (dec_false fact1771) (dec_false fact1772) (dec_false fact1773) (dec_false
    fact1774) (dec_false fact1775) (dec_true fact1777) (dec_false fact1779) (dec_true fact1781)

/-- Existence of the indicated topological profile. -/
theorem existsRow1062 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671378435 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.CofiniteRealChain))), inferInstance, realises1062⟩
-- 000000000011111000100000000101: wedge( wedge( cofinite-real-chain,
--   opc-hewitt-star-doubled-circle), open-extension( double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1063 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤)))) := ⟨fact1783, fact1784, fact1785, fact1786, fact1787, fact1788,
    fact1789, fact1791, fact1793, fact1794, fact1796, fact1798, fact1800, fact1802, fact1804,
    fact1806, fact1807, fact1808, fact1810, fact1811, fact1812, fact1813, fact1814, fact1815,
    fact1816, fact1817, fact1818, fact1820, fact1822, fact1824⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1063 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OpenExtension (ℝ ×
    WithTopology Bool ⊤))) = (fun i ↦ (671382528 : Nat).testBit i.val) :=
  Core.mk_realises 671382528 (dec_false fact1783) (dec_false fact1784) (dec_false fact1785)
    (dec_false fact1786) (dec_false fact1787) (dec_false fact1788) (dec_false fact1789) (dec_false
    fact1791) (dec_false fact1793) (dec_false fact1794) (dec_true fact1796) (dec_true fact1798)
    (dec_true fact1800) (dec_true fact1802) (dec_true fact1804) (dec_false fact1806) (dec_false
    fact1807) (dec_false fact1808) (dec_true fact1810) (dec_false fact1811) (dec_false fact1812)
    (dec_false fact1813) (dec_false fact1814) (dec_false fact1815) (dec_false fact1816) (dec_false
    fact1817) (dec_false fact1818) (dec_true fact1820) (dec_false fact1822) (dec_true fact1824)

/-- Existence of the indicated topological profile. -/
theorem existsRow1063 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671382528 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1063⟩
-- 100000000011111000100000000101: wedge( wedge( cofinite-real-chain,
--   opc-hewitt-star-doubled-circle), overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1064 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval))) := ⟨fact1826, fact1827, fact1828, fact1829, fact1830,
    fact1831, fact1832, fact1833, fact1834, fact1835, fact1836, fact1837, fact1838, fact1839,
    fact1840, fact1841, fact1844, fact1845, fact1846, fact1847, fact1848, fact1849, fact1850,
    fact1851, fact1842, fact1852, fact1853, fact1854, fact1855, fact1856⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1064 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)) (TopologyByExample.OverlappingInterval)) = (fun
    i ↦ (671382529 : Nat).testBit i.val) :=
  Core.mk_realises 671382529 (dec_true fact1826) (dec_false fact1827) (dec_false fact1828)
    (dec_false fact1829) (dec_false fact1830) (dec_false fact1831) (dec_false fact1832) (dec_false
    fact1833) (dec_false fact1834) (dec_false fact1835) (dec_true fact1836) (dec_true fact1837)
    (dec_true fact1838) (dec_true fact1839) (dec_true fact1840) (dec_false fact1841) (dec_false
    fact1844) (dec_false fact1845) (dec_true fact1846) (dec_false fact1847) (dec_false fact1848)
    (dec_false fact1849) (dec_false fact1850) (dec_false fact1851) (dec_false fact1842) (dec_false
    fact1852) (dec_false fact1853) (dec_true fact1854) (dec_false fact1855) (dec_true fact1856)

/-- Existence of the indicated topological profile. -/
theorem existsRow1064 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671382529 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1064⟩
-- 110000000011111000100000000101: wedge(cofinite-real-chain, opc-hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1065 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle))) := ⟨fact1825, fact1857, fact1858, fact1859,
    fact1860, fact1861, fact1862, fact1790, fact1792, fact1863, fact1795, fact1797, fact1799,
    fact1801, fact1803, fact1805, fact1864, fact1865, fact1809, fact1866, fact1867, fact1868,
    fact1869, fact1870, fact1871, fact1872, fact1873, fact1819, fact1821, fact1823⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1065 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittStarDoubledCircle)) = (fun i
    ↦ (671382531 : Nat).testBit i.val) :=
  Core.mk_realises 671382531 (dec_true fact1825) (dec_true fact1857) (dec_false fact1858)
    (dec_false fact1859) (dec_false fact1860) (dec_false fact1861) (dec_false fact1862) (dec_false
    fact1790) (dec_false fact1792) (dec_false fact1863) (dec_true fact1795) (dec_true fact1797)
    (dec_true fact1799) (dec_true fact1801) (dec_true fact1803) (dec_false fact1805) (dec_false
    fact1864) (dec_false fact1865) (dec_true fact1809) (dec_false fact1866) (dec_false fact1867)
    (dec_false fact1868) (dec_false fact1869) (dec_false fact1870) (dec_false fact1871) (dec_false
    fact1872) (dec_false fact1873) (dec_true fact1819) (dec_false fact1821) (dec_true fact1823)

/-- Existence of the indicated topological profile. -/
theorem existsRow1065 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671382531 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittStarDoubledCircle)), inferInstance, realises1065⟩
-- 000000000011011100100000000101: wedge( wedge( cofinite-real-chain, opc-hewitt-telophase),
--   open-extension( double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1066 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤)))) := ⟨fact1875, fact1876, fact1877,
    fact1878, fact1879, fact1880, fact1881, fact1883, fact1885, fact1886, fact1888, fact1890,
    fact1892, fact1894, fact1896, fact1898, fact1899, fact1900, fact1902, fact1903, fact1904,
    fact1905, fact1906, fact1907, fact1908, fact1909, fact1910, fact1912, fact1914, fact1916⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1066 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))) = (fun i ↦ (671411200 : Nat).testBit i.val) :=
  Core.mk_realises 671411200 (dec_false fact1875) (dec_false fact1876) (dec_false fact1877)
    (dec_false fact1878) (dec_false fact1879) (dec_false fact1880) (dec_false fact1881) (dec_false
    fact1883) (dec_false fact1885) (dec_false fact1886) (dec_true fact1888) (dec_true fact1890)
    (dec_false fact1892) (dec_true fact1894) (dec_true fact1896) (dec_true fact1898) (dec_false
    fact1899) (dec_false fact1900) (dec_true fact1902) (dec_false fact1903) (dec_false fact1904)
    (dec_false fact1905) (dec_false fact1906) (dec_false fact1907) (dec_false fact1908) (dec_false
    fact1909) (dec_false fact1910) (dec_true fact1912) (dec_false fact1914) (dec_true fact1916)

/-- Existence of the indicated topological profile. -/
theorem existsRow1066 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671411200 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1066⟩
-- 100000000011011100100000000101: wedge( wedge( cofinite-real-chain, opc-hewitt-telophase),
--   overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1067 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval))) := ⟨fact1918, fact1919, fact1920, fact1921, fact1922,
    fact1923, fact1924, fact1925, fact1926, fact1927, fact1928, fact1929, fact1930, fact1931,
    fact1932, fact1933, fact1935, fact1936, fact1937, fact1938, fact1939, fact1940, fact1941,
    fact1942, fact1934, fact1943, fact1944, fact1945, fact1946, fact1947⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1067 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (671411201 : Nat).testBit i.val) :=
  Core.mk_realises 671411201 (dec_true fact1918) (dec_false fact1919) (dec_false fact1920)
    (dec_false fact1921) (dec_false fact1922) (dec_false fact1923) (dec_false fact1924) (dec_false
    fact1925) (dec_false fact1926) (dec_false fact1927) (dec_true fact1928) (dec_true fact1929)
    (dec_false fact1930) (dec_true fact1931) (dec_true fact1932) (dec_true fact1933) (dec_false
    fact1935) (dec_false fact1936) (dec_true fact1937) (dec_false fact1938) (dec_false fact1939)
    (dec_false fact1940) (dec_false fact1941) (dec_false fact1942) (dec_false fact1934) (dec_false
    fact1943) (dec_false fact1944) (dec_true fact1945) (dec_false fact1946) (dec_true fact1947)

/-- Existence of the indicated topological profile. -/
theorem existsRow1067 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671411201 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1067⟩
-- 110000000011011100100000000101: wedge(cofinite-real-chain, opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1068 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase))) := ⟨fact1917, fact1948, fact1949, fact1950, fact1951,
    fact1952, fact1953, fact1882, fact1884, fact1954, fact1887, fact1889, fact1891, fact1893,
    fact1895, fact1897, fact1955, fact1956, fact1901, fact1957, fact1958, fact1959, fact1960,
    fact1961, fact1962, fact1963, fact1964, fact1911, fact1913, fact1915⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1068 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.CofiniteRealChain) (TopologyByExample.OpcHewittTelophase)) = (fun i ↦
    (671411203 : Nat).testBit i.val) :=
  Core.mk_realises 671411203 (dec_true fact1917) (dec_true fact1948) (dec_false fact1949)
    (dec_false fact1950) (dec_false fact1951) (dec_false fact1952) (dec_false fact1953) (dec_false
    fact1882) (dec_false fact1884) (dec_false fact1954) (dec_true fact1887) (dec_true fact1889)
    (dec_false fact1891) (dec_true fact1893) (dec_true fact1895) (dec_true fact1897) (dec_false
    fact1955) (dec_false fact1956) (dec_true fact1901) (dec_false fact1957) (dec_false fact1958)
    (dec_false fact1959) (dec_false fact1960) (dec_false fact1961) (dec_false fact1962) (dec_false
    fact1963) (dec_false fact1964) (dec_true fact1911) (dec_false fact1913) (dec_true fact1915)

/-- Existence of the indicated topological profile. -/
theorem existsRow1068 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671411203 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.CofiniteRealChain)
    (TopologyByExample.OpcHewittTelophase)), inferInstance, realises1068⟩
-- 110000000010000000010000000101: product(opc-rationals, bernstein-connected-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1077 : (T0Space ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier))) ∧
    (T1Space ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(T2Space ((OnePoint
    ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(T25Space ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(RegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompletelyRegularSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(NormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(CompletelyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (PreconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(LocallyPathConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(TotallyDisconnectedSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TotallySeparatedSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(DiscreteTopology ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    ℚ) × (TopologyByExample.BernsteinPlane.carrier)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier))) ∧ (¬(CompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier)))) ∧ (ParacompactSpace ((OnePoint ℚ) ×
    (TopologyByExample.BernsteinPlane.carrier))) := ⟨fact1965, fact1966, fact1968, fact1969,
    fact1970, fact1971, fact1972, fact1973, fact1974, fact1975, fact1976, fact1977, fact1978,
    fact1979, fact1980, fact1981, fact1982, fact1983, fact1984, fact1985, fact1986, fact1987,
    fact1988, fact1989, fact1990, fact1991, fact1992, fact1993, fact1994, fact1995⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1077 : Core.studyRow ((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)) =
    (fun i ↦ (671613955 : Nat).testBit i.val) :=
  Core.mk_realises 671613955 (dec_true fact1965) (dec_true fact1966) (dec_false fact1968)
    (dec_false fact1969) (dec_false fact1970) (dec_false fact1971) (dec_false fact1972) (dec_false
    fact1973) (dec_false fact1974) (dec_false fact1975) (dec_true fact1976) (dec_false fact1977)
    (dec_false fact1978) (dec_false fact1979) (dec_false fact1980) (dec_false fact1981) (dec_false
    fact1982) (dec_false fact1983) (dec_false fact1984) (dec_true fact1985) (dec_false fact1986)
    (dec_false fact1987) (dec_false fact1988) (dec_false fact1989) (dec_false fact1990) (dec_false
    fact1991) (dec_false fact1992) (dec_true fact1993) (dec_false fact1994) (dec_true fact1995)

/-- Existence of the indicated topological profile. -/
theorem existsRow1077 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671613955 : Nat).testBit i.val) :=
  ⟨((OnePoint ℚ) × (TopologyByExample.BernsteinPlane.carrier)), inferInstance, realises1077⟩
-- 000000011010000000000000000111: wedge( closed-long-ray, open-extension(
--   omega-one-tail-rationals-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1183 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete)))) :=
    ⟨fact1998, fact2000, fact2002, fact2004, fact2006, fact2008, fact2010, fact2012, fact2014,
    fact2015, fact2017, fact2018, fact2019, fact2021, fact2022, fact2023, fact2025, fact2026,
    fact2027, fact2028, fact2029, fact2030, fact2031, fact2032, fact2033, fact2034, fact2035,
    fact2038, fact2040, fact2042⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1183 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension
    (TopologyByExample.OmegaOneTailRationalsIndiscrete))) = (fun i ↦ (939525504 : Nat).testBit
    i.val) :=
  Core.mk_realises 939525504 (dec_false fact1998) (dec_false fact2000) (dec_false fact2002)
    (dec_false fact2004) (dec_false fact2006) (dec_false fact2008) (dec_false fact2010) (dec_true
    fact2012) (dec_true fact2014) (dec_false fact2015) (dec_true fact2017) (dec_false fact2018)
    (dec_false fact2019) (dec_false fact2021) (dec_false fact2022) (dec_false fact2023) (dec_false
    fact2025) (dec_false fact2026) (dec_false fact2027) (dec_false fact2028) (dec_false fact2029)
    (dec_false fact2030) (dec_false fact2031) (dec_false fact2032) (dec_false fact2033) (dec_false
    fact2034) (dec_false fact2035) (dec_true fact2038) (dec_true fact2040) (dec_true fact2042)

/-- Existence of the indicated topological profile. -/
theorem existsRow1183 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525504 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (TopologyByExample.OmegaOneTailRationalsIndiscrete))),
    inferInstance, realises1183⟩
-- 000000000011000000000000000111: indiscrete-tail-blowup(opc-hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1189 : (¬(T0Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T1Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(T2Space (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb))) := ⟨fact2043, fact2044, fact2049, fact2050,
    fact2051, fact2048, fact2053, fact2054, fact2055, fact2057, fact2058, fact2059, fact2060,
    fact2061, fact2062, fact2063, fact2064, fact2065, fact2066, fact2067, fact2068, fact2069,
    fact2070, fact2071, fact2072, fact2073, fact2074, fact2075, fact2076, fact2077⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1189 : Core.studyRow (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpcHewittCondensedComb)) = (fun i ↦ (939527168 : Nat).testBit i.val) :=
  Core.mk_realises 939527168 (dec_false fact2043) (dec_false fact2044) (dec_false fact2049)
    (dec_false fact2050) (dec_false fact2051) (dec_false fact2048) (dec_false fact2053) (dec_false
    fact2054) (dec_false fact2055) (dec_false fact2057) (dec_true fact2058) (dec_true fact2059)
    (dec_false fact2060) (dec_false fact2061) (dec_false fact2062) (dec_false fact2063) (dec_false
    fact2064) (dec_false fact2065) (dec_false fact2066) (dec_false fact2067) (dec_false fact2068)
    (dec_false fact2069) (dec_false fact2070) (dec_false fact2071) (dec_false fact2072) (dec_false
    fact2073) (dec_false fact2074) (dec_true fact2075) (dec_true fact2076) (dec_true fact2077)

/-- Existence of the indicated topological profile. -/
theorem existsRow1189 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939527168 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpcHewittCondensedComb)),
    inferInstance, realises1189⟩
-- 100000000000010000000000000111: sum(long-circle, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1213 : (T0Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(T25Space ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(RegularSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PreconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval))) ∧
    (CompactSpace ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval))) ∧ (ParacompactSpace ((OnePoint
    TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval))) := ⟨fact2078,
    fact2079, fact2080, fact2081, fact2082, fact2083, fact2084, fact2085, fact2086, fact2087,
    fact2089, fact2090, fact2091, fact2092, fact2093, fact2094, fact2095, fact2096, fact2097,
    fact2098, fact2099, fact2100, fact2101, fact2102, fact2103, fact2104, fact2105, fact2106,
    fact2107, fact2108⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1213 : Core.studyRow ((OnePoint TopologyByExample.OpenLongRay) ⊕
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (939532289 : Nat).testBit i.val) :=
  Core.mk_realises 939532289 (dec_true fact2078) (dec_false fact2079) (dec_false fact2080)
    (dec_false fact2081) (dec_false fact2082) (dec_false fact2083) (dec_false fact2084) (dec_false
    fact2085) (dec_false fact2086) (dec_false fact2087) (dec_false fact2089) (dec_false fact2090)
    (dec_false fact2091) (dec_true fact2092) (dec_false fact2093) (dec_false fact2094) (dec_false
    fact2095) (dec_false fact2096) (dec_false fact2097) (dec_false fact2098) (dec_false fact2099)
    (dec_false fact2100) (dec_false fact2101) (dec_false fact2102) (dec_false fact2103) (dec_false
    fact2104) (dec_false fact2105) (dec_true fact2106) (dec_true fact2107) (dec_true fact2108)

/-- Existence of the indicated topological profile. -/
theorem existsRow1213 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939532289 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.OpenLongRay) ⊕ (TopologyByExample.OverlappingInterval)),
    inferInstance, realises1213⟩
-- 110000000011010000000000000111: wedge(long-circle, opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1236 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase))) := ⟨fact2109, fact2110, fact2111, fact2112, fact2113,
    fact2114, fact2115, fact2116, fact2117, fact2118, fact2119, fact2120, fact2121, fact2122,
    fact2123, fact2124, fact2125, fact2126, fact2127, fact2128, fact2129, fact2130, fact2131,
    fact2132, fact2133, fact2134, fact2135, fact2136, fact2137, fact2138⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1236 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.OpcHewittTelophase)) = (fun i ↦ (939535363 :
    Nat).testBit i.val) :=
  Core.mk_realises 939535363 (dec_true fact2109) (dec_true fact2110) (dec_false fact2111)
    (dec_false fact2112) (dec_false fact2113) (dec_false fact2114) (dec_false fact2115) (dec_false
    fact2116) (dec_false fact2117) (dec_false fact2118) (dec_true fact2119) (dec_true fact2120)
    (dec_false fact2121) (dec_true fact2122) (dec_false fact2123) (dec_false fact2124) (dec_false
    fact2125) (dec_false fact2126) (dec_false fact2127) (dec_false fact2128) (dec_false fact2129)
    (dec_false fact2130) (dec_false fact2131) (dec_false fact2132) (dec_false fact2133) (dec_false
    fact2134) (dec_false fact2135) (dec_true fact2136) (dec_true fact2137) (dec_true fact2138)

/-- Existence of the indicated topological profile. -/
theorem existsRow1236 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535363 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.OpcHewittTelophase)), inferInstance, realises1236⟩
-- 000000000000011000000000000111: sum( overlapping-interval, indiscrete-loop-blowup(
--   overlapping-interval))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1254 : (¬(T0Space ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))))) ∧
    (¬(T1Space ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(T2Space
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(T25Space
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(RegularSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(NormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)))) ∧ (CompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)))) ∧ (ParacompactSpace
    ((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval)))) := ⟨fact2140, fact2142, fact2147, fact2149,
    fact2151, fact2152, fact2154, fact2156, fact2158, fact2160, fact2162, fact2163, fact2164,
    fact2166, fact2168, fact2170, fact2171, fact2172, fact2173, fact2175, fact2177, fact2179,
    fact2181, fact2183, fact2185, fact2187, fact2189, fact2191, fact2193, fact2195⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1254 : Core.studyRow ((TopologyByExample.OverlappingInterval) ⊕
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OverlappingInterval))) = (fun i ↦
    (939548672 : Nat).testBit i.val) :=
  Core.mk_realises 939548672 (dec_false fact2140) (dec_false fact2142) (dec_false fact2147)
    (dec_false fact2149) (dec_false fact2151) (dec_false fact2152) (dec_false fact2154) (dec_false
    fact2156) (dec_false fact2158) (dec_false fact2160) (dec_false fact2162) (dec_false fact2163)
    (dec_false fact2164) (dec_true fact2166) (dec_true fact2168) (dec_false fact2170) (dec_false
    fact2171) (dec_false fact2172) (dec_false fact2173) (dec_false fact2175) (dec_false fact2177)
    (dec_false fact2179) (dec_false fact2181) (dec_false fact2183) (dec_false fact2185) (dec_false
    fact2187) (dec_false fact2189) (dec_true fact2191) (dec_true fact2193) (dec_true fact2195)

/-- Existence of the indicated topological profile. -/
theorem existsRow1254 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548672 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OverlappingInterval) ⊕ (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OverlappingInterval))), inferInstance, realises1254⟩
-- 110000000000011000000000000111: sum( opc-hewitt-star-doubled-circle,
--   opc-hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1256 : (T0Space ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (T1Space
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(T2Space
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(T25Space
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.OpcHewittStarDoubledCircle)
    ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (LocallyConnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.OpcHewittStarDoubledCircle)
    ⊕ (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (CompactSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (ParacompactSpace
    ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle))) := ⟨fact2196, fact2197, fact2198, fact2199,
    fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2206, fact2207, fact2208,
    fact2209, fact2210, fact2211, fact2212, fact2214, fact2215, fact2213, fact2216, fact2217,
    fact2218, fact2219, fact2220, fact2221, fact2222, fact2223, fact2224, fact2225⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1256 : Core.studyRow ((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)) = (fun i ↦ (939548675 : Nat).testBit i.val) :=
  Core.mk_realises 939548675 (dec_true fact2196) (dec_true fact2197) (dec_false fact2198)
    (dec_false fact2199) (dec_false fact2200) (dec_false fact2201) (dec_false fact2202) (dec_false
    fact2203) (dec_false fact2204) (dec_false fact2205) (dec_false fact2206) (dec_false fact2207)
    (dec_false fact2208) (dec_true fact2209) (dec_true fact2210) (dec_false fact2211) (dec_false
    fact2212) (dec_false fact2214) (dec_false fact2215) (dec_false fact2213) (dec_false fact2216)
    (dec_false fact2217) (dec_false fact2218) (dec_false fact2219) (dec_false fact2220) (dec_false
    fact2221) (dec_false fact2222) (dec_true fact2223) (dec_true fact2224) (dec_true fact2225)

/-- Existence of the indicated topological profile. -/
theorem existsRow1256 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939548675 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.OpcHewittStarDoubledCircle) ⊕
    (TopologyByExample.OpcHewittStarDoubledCircle)), inferInstance, realises1256⟩
-- 000000000011011000000000000111: indiscrete-loop-blowup(opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1264 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase))) := ⟨fact2226, fact2227, fact2231, fact2232, fact2233,
    fact2230, fact2234, fact2235, fact2236, fact2237, fact2238, fact2239, fact2240, fact2241,
    fact2242, fact2243, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250,
    fact2251, fact2252, fact2253, fact2254, fact2255, fact2256, fact2257⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1264 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.OpcHewittTelophase)) = (fun i ↦ (939551744 : Nat).testBit i.val) :=
  Core.mk_realises 939551744 (dec_false fact2226) (dec_false fact2227) (dec_false fact2231)
    (dec_false fact2232) (dec_false fact2233) (dec_false fact2230) (dec_false fact2234) (dec_false
    fact2235) (dec_false fact2236) (dec_false fact2237) (dec_true fact2238) (dec_true fact2239)
    (dec_false fact2240) (dec_true fact2241) (dec_true fact2242) (dec_false fact2243) (dec_false
    fact2244) (dec_false fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false fact2248)
    (dec_false fact2249) (dec_false fact2250) (dec_false fact2251) (dec_false fact2252) (dec_false
    fact2253) (dec_false fact2254) (dec_true fact2255) (dec_true fact2256) (dec_true fact2257)

/-- Existence of the indicated topological profile. -/
theorem existsRow1264 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551744 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.OpcHewittTelophase)), inferInstance,
    realises1264⟩
-- 110000000011111000000000000111: wedge(unit-interval, opc-hewitt-star-doubled-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1276 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpcHewittStarDoubledCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle))) := ⟨fact2258, fact2259, fact2260, fact2261,
    fact2262, fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269, fact2270,
    fact2271, fact2272, fact2273, fact2274, fact2275, fact2276, fact2277, fact2278, fact2279,
    fact2280, fact2281, fact2282, fact2283, fact2284, fact2285, fact2286, fact2287⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1276 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)) = (fun i ↦ (939555843 : Nat).testBit i.val) :=
  Core.mk_realises 939555843 (dec_true fact2258) (dec_true fact2259) (dec_false fact2260)
    (dec_false fact2261) (dec_false fact2262) (dec_false fact2263) (dec_false fact2264) (dec_false
    fact2265) (dec_false fact2266) (dec_false fact2267) (dec_true fact2268) (dec_true fact2269)
    (dec_true fact2270) (dec_true fact2271) (dec_true fact2272) (dec_false fact2273) (dec_false
    fact2274) (dec_false fact2275) (dec_false fact2276) (dec_false fact2277) (dec_false fact2278)
    (dec_false fact2279) (dec_false fact2280) (dec_false fact2281) (dec_false fact2282) (dec_false
    fact2283) (dec_false fact2284) (dec_true fact2285) (dec_true fact2286) (dec_true fact2287)

/-- Existence of the indicated topological profile. -/
theorem existsRow1276 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939555843 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpcHewittStarDoubledCircle)), inferInstance, realises1276⟩
-- 100000000011111100000000000111: uniform-cone(overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1300 : (T0Space (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) ∧ (ParacompactSpace (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval))) := ⟨fact2288, fact2289, fact2290, fact2291, fact2292,
    fact2293, fact2294, fact2295, fact2296, fact2297, fact2299, fact2298, fact2300, fact2301,
    fact2302, fact2303, fact2304, fact2305, fact2306, fact2307, fact2308, fact2309, fact2310,
    fact2311, fact2313, fact2312, fact2314, fact2315, fact2316, fact2317⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1300 : Core.studyRow (TopologyByExample.UniformCone
    (TopologyByExample.OverlappingInterval)) = (fun i ↦ (939588609 : Nat).testBit i.val) :=
  Core.mk_realises 939588609 (dec_true fact2288) (dec_false fact2289) (dec_false fact2290)
    (dec_false fact2291) (dec_false fact2292) (dec_false fact2293) (dec_false fact2294) (dec_false
    fact2295) (dec_false fact2296) (dec_false fact2297) (dec_true fact2299) (dec_true fact2298)
    (dec_true fact2300) (dec_true fact2301) (dec_true fact2302) (dec_true fact2303) (dec_false
    fact2304) (dec_false fact2305) (dec_false fact2306) (dec_false fact2307) (dec_false fact2308)
    (dec_false fact2309) (dec_false fact2310) (dec_false fact2311) (dec_false fact2313) (dec_false
    fact2312) (dec_false fact2314) (dec_true fact2315) (dec_true fact2316) (dec_true fact2317)

/-- Existence of the indicated topological profile. -/
theorem existsRow1300 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588609 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone (TopologyByExample.OverlappingInterval)), inferInstance,
    realises1300⟩
-- 000000000010000000100000000111: product(indiscrete-reals, opc-rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1312 : (¬(T0Space ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(T1Space
    ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(T2Space ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(T25Space ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(RegularSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(NormalSpace ((WithTopology (ℝ) ⊤) × (OnePoint
    ℚ)))) ∧ (¬(CompletelyNormalSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (PreconnectedSpace
    ((WithTopology (ℝ) ⊤) × (OnePoint ℚ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((WithTopology
    (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(LocallyConnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(LocallyPathConnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TotallyDisconnectedSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology (ℝ) ⊤) ×
    (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(DiscreteTopology ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ))) ∧
    (CompactSpace ((WithTopology (ℝ) ⊤) × (OnePoint ℚ))) ∧ (ParacompactSpace ((WithTopology (ℝ) ⊤)
    × (OnePoint ℚ))) := ⟨fact2318, fact2319, fact2320, fact2321, fact2322, fact2323, fact2324,
    fact2325, fact2326, fact2327, fact2328, fact2329, fact2330, fact2331, fact2332, fact2333,
    fact2334, fact2335, fact2336, fact2337, fact2338, fact2339, fact2340, fact2341, fact2342,
    fact2343, fact2344, fact2345, fact2346, fact2347⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1312 : Core.studyRow ((WithTopology (ℝ) ⊤) × (OnePoint ℚ)) = (fun i ↦ (939787264 :
    Nat).testBit i.val) :=
  Core.mk_realises 939787264 (dec_false fact2318) (dec_false fact2319) (dec_false fact2320)
    (dec_false fact2321) (dec_false fact2322) (dec_false fact2323) (dec_false fact2324) (dec_false
    fact2325) (dec_false fact2326) (dec_false fact2327) (dec_true fact2328) (dec_false fact2329)
    (dec_false fact2330) (dec_false fact2331) (dec_false fact2332) (dec_false fact2333) (dec_false
    fact2334) (dec_false fact2335) (dec_true fact2336) (dec_false fact2337) (dec_false fact2338)
    (dec_false fact2339) (dec_false fact2340) (dec_false fact2341) (dec_false fact2342) (dec_false
    fact2343) (dec_false fact2344) (dec_true fact2345) (dec_true fact2346) (dec_true fact2347)

/-- Existence of the indicated topological profile. -/
theorem existsRow1312 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939787264 : Nat).testBit i.val) :=
  ⟨((WithTopology (ℝ) ⊤) × (OnePoint ℚ)), inferInstance, realises1312⟩
-- 110000000010000000100000000111: product(cofinite-reals, opc-rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1314 : (T0Space ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧ (T1Space
    ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧ (¬(T2Space ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(T25Space ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(RegularSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(CompletelyRegularSpace
    ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(NormalSpace ((CofiniteTopology ℝ) × (OnePoint
    ℚ)))) ∧ (¬(CompletelyNormalSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(PerfectlyNormalSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (PreconnectedSpace
    ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(LocallyConnectedSpace ((CofiniteTopology ℝ) ×
    (OnePoint ℚ)))) ∧ (¬(LocallyPathConnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TotallyDisconnectedSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧ (¬(ZeroDimensionalSpace ((CofiniteTopology ℝ) ×
    (OnePoint ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(DiscreteTopology ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((CofiniteTopology ℝ) × (OnePoint ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧
    (CompactSpace ((CofiniteTopology ℝ) × (OnePoint ℚ))) ∧ (ParacompactSpace ((CofiniteTopology ℝ)
    × (OnePoint ℚ))) := ⟨fact2348, fact2349, fact2351, fact2352, fact2353, fact2354, fact2355,
    fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363, fact2364,
    fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371, fact2372, fact2373,
    fact2374, fact2375, fact2376, fact2377, fact2378⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1314 : Core.studyRow ((CofiniteTopology ℝ) × (OnePoint ℚ)) = (fun i ↦ (939787267 :
    Nat).testBit i.val) :=
  Core.mk_realises 939787267 (dec_true fact2348) (dec_true fact2349) (dec_false fact2351)
    (dec_false fact2352) (dec_false fact2353) (dec_false fact2354) (dec_false fact2355) (dec_false
    fact2356) (dec_false fact2357) (dec_false fact2358) (dec_true fact2359) (dec_false fact2360)
    (dec_false fact2361) (dec_false fact2362) (dec_false fact2363) (dec_false fact2364) (dec_false
    fact2365) (dec_false fact2366) (dec_true fact2367) (dec_false fact2368) (dec_false fact2369)
    (dec_false fact2370) (dec_false fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false
    fact2374) (dec_false fact2375) (dec_true fact2376) (dec_true fact2377) (dec_true fact2378)

/-- Existence of the indicated topological profile. -/
theorem existsRow1314 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939787267 : Nat).testBit i.val) :=
  ⟨((CofiniteTopology ℝ) × (OnePoint ℚ)), inferInstance, realises1314⟩
-- 100000000011000000100000000111: wedge(integer-broom, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1316 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval))) := ⟨fact2379, fact2380, fact2381, fact2382, fact2383,
    fact2384, fact2385, fact2386, fact2387, fact2388, fact2389, fact2390, fact2391, fact2392,
    fact2393, fact2394, fact2397, fact2396, fact2398, fact2399, fact2400, fact2401, fact2402,
    fact2403, fact2404, fact2405, fact2406, fact2407, fact2408, fact2409⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1316 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IntegerBroom) (TopologyByExample.OverlappingInterval)) = (fun i ↦ (939789313
    : Nat).testBit i.val) :=
  Core.mk_realises 939789313 (dec_true fact2379) (dec_false fact2380) (dec_false fact2381)
    (dec_false fact2382) (dec_false fact2383) (dec_false fact2384) (dec_false fact2385) (dec_false
    fact2386) (dec_false fact2387) (dec_false fact2388) (dec_true fact2389) (dec_true fact2390)
    (dec_false fact2391) (dec_false fact2392) (dec_false fact2393) (dec_false fact2394) (dec_false
    fact2397) (dec_false fact2396) (dec_true fact2398) (dec_false fact2399) (dec_false fact2400)
    (dec_false fact2401) (dec_false fact2402) (dec_false fact2403) (dec_false fact2404) (dec_false
    fact2405) (dec_false fact2406) (dec_true fact2407) (dec_true fact2408) (dec_true fact2409)

/-- Existence of the indicated topological profile. -/
theorem existsRow1316 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789313 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IntegerBroom)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1316⟩
-- 110000000011000000100000000111: wedge(opc-hewitt-condensed-comb, opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1317 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase))) :=
    ⟨fact2410, fact2411, fact2412, fact2414, fact2416, fact2417, fact2418, fact2419, fact2420,
    fact2421, fact2422, fact2423, fact2424, fact2425, fact2426, fact2427, fact2428, fact2429,
    fact2430, fact2431, fact2433, fact2435, fact2437, fact2439, fact2441, fact2443, fact2445,
    fact2446, fact2447, fact2448⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1317 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedComb) (TopologyByExample.OpcHewittTelophase)) = (fun i ↦
    (939789315 : Nat).testBit i.val) :=
  Core.mk_realises 939789315 (dec_true fact2410) (dec_true fact2411) (dec_false fact2412)
    (dec_false fact2414) (dec_false fact2416) (dec_false fact2417) (dec_false fact2418) (dec_false
    fact2419) (dec_false fact2420) (dec_false fact2421) (dec_true fact2422) (dec_true fact2423)
    (dec_false fact2424) (dec_false fact2425) (dec_false fact2426) (dec_false fact2427) (dec_false
    fact2428) (dec_false fact2429) (dec_true fact2430) (dec_false fact2431) (dec_false fact2433)
    (dec_false fact2435) (dec_false fact2437) (dec_false fact2439) (dec_false fact2441) (dec_false
    fact2443) (dec_false fact2445) (dec_true fact2446) (dec_true fact2447) (dec_true fact2448)

/-- Existence of the indicated topological profile. -/
theorem existsRow1317 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939789315 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedComb)
    (TopologyByExample.OpcHewittTelophase)), inferInstance, realises1317⟩
-- 000000000011100000100000000111: product(indiscrete-pair, opc-hewitt-condensed-comb)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1322 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(RegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(CompletelyRegularSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(NormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (PreconnectedSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.OpcHewittCondensedComb))) ∧ (TopologyByExample.PathPreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb))) ∧
    (TopologyByExample.ArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb))) ∧ (¬(LocallyConnectedSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(LocallyPathConnectedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.StronglyConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TotallyDisconnectedSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TotallySeparatedSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(ZeroDimensionalSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(DiscreteTopology ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb))) ∧ (CompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb))) ∧ (ParacompactSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb))) := ⟨fact2450, fact2451,
    fact2452, fact2453, fact2454, fact2455, fact2456, fact2457, fact2458, fact2459, fact2460,
    fact2461, fact2462, fact2463, fact2464, fact2465, fact2467, fact2468, fact2469, fact2470,
    fact2471, fact2472, fact2473, fact2474, fact2475, fact2476, fact2477, fact2478, fact2479,
    fact2480⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1322 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedComb)) = (fun i ↦ (939793408 : Nat).testBit i.val) :=
  Core.mk_realises 939793408 (dec_false fact2450) (dec_false fact2451) (dec_false fact2452)
    (dec_false fact2453) (dec_false fact2454) (dec_false fact2455) (dec_false fact2456) (dec_false
    fact2457) (dec_false fact2458) (dec_false fact2459) (dec_true fact2460) (dec_true fact2461)
    (dec_true fact2462) (dec_false fact2463) (dec_false fact2464) (dec_false fact2465) (dec_false
    fact2467) (dec_false fact2468) (dec_true fact2469) (dec_false fact2470) (dec_false fact2471)
    (dec_false fact2472) (dec_false fact2473) (dec_false fact2474) (dec_false fact2475) (dec_false
    fact2476) (dec_false fact2477) (dec_true fact2478) (dec_true fact2479) (dec_true fact2480)

/-- Existence of the indicated topological profile. -/
theorem existsRow1322 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793408 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedComb)), inferInstance,
    realises1322⟩
-- 110000000011100000100000000111: opc-hewitt-condensed-comb

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1324 : (T0Space TopologyByExample.OpcHewittCondensedComb) ∧ (T1Space
    TopologyByExample.OpcHewittCondensedComb) ∧ (¬(T2Space
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(T25Space
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(RegularSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(NormalSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (PreconnectedSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittCondensedComb)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittCondensedComb)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (CompactSpace
    TopologyByExample.OpcHewittCondensedComb) ∧ (ParacompactSpace
    TopologyByExample.OpcHewittCondensedComb) := ⟨fact819, fact821, fact823, fact2413, fact2415,
    fact2047, fact2052, Shared03.fact746, Shared03.fact728, fact2056, Shared03.fact730,
    Shared03.fact748, Shared03.fact718, Shared03.fact739, Shared03.fact740, fact1417, fact2481,
    fact1420, Shared03.fact729, fact842, fact2432, fact2434, fact2436, fact2438, fact2440,
    fact2442, fact2444, Shared03.fact733, Shared03.fact719, Shared03.fact747⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1324 : Core.studyRow (TopologyByExample.OpcHewittCondensedComb) = (fun i ↦
    (939793411 : Nat).testBit i.val) :=
  Core.mk_realises 939793411 (dec_true fact819) (dec_true fact821) (dec_false fact823) (dec_false
    fact2413) (dec_false fact2415) (dec_false fact2047) (dec_false fact2052) (dec_false
    Shared03.fact746) (dec_false Shared03.fact728) (dec_false fact2056) (dec_true Shared03.fact730)
    (dec_true Shared03.fact748) (dec_true Shared03.fact718) (dec_false Shared03.fact739) (dec_false
    Shared03.fact740) (dec_false fact1417) (dec_false fact2481) (dec_false fact1420) (dec_true
    Shared03.fact729) (dec_false fact842) (dec_false fact2432) (dec_false fact2434) (dec_false
    fact2436) (dec_false fact2438) (dec_false fact2440) (dec_false fact2442) (dec_false fact2444)
    (dec_true Shared03.fact733) (dec_true Shared03.fact719) (dec_true Shared03.fact747)

/-- Existence of the indicated topological profile. -/
theorem existsRow1324 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939793411 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpcHewittCondensedComb), inferInstance, realises1324⟩
-- 100000000011010000100000000111: wedge(overlapping-interval, open-extension(kirch-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1333 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace)))) := ⟨fact2482, fact2483,
    fact2484, fact2485, fact2486, fact2487, fact2488, fact2489, fact2490, fact2491, fact2492,
    fact2493, fact2494, fact2495, fact2496, fact2497, fact2499, fact2498, fact2500, fact2501,
    fact2502, fact2503, fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510,
    fact2511⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1333 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.KirchSpace))) = (fun i ↦ (939797505 : Nat).testBit i.val) :=
  Core.mk_realises 939797505 (dec_true fact2482) (dec_false fact2483) (dec_false fact2484)
    (dec_false fact2485) (dec_false fact2486) (dec_false fact2487) (dec_false fact2488) (dec_false
    fact2489) (dec_false fact2490) (dec_false fact2491) (dec_true fact2492) (dec_true fact2493)
    (dec_false fact2494) (dec_true fact2495) (dec_false fact2496) (dec_false fact2497) (dec_false
    fact2499) (dec_false fact2498) (dec_true fact2500) (dec_false fact2501) (dec_false fact2502)
    (dec_false fact2503) (dec_false fact2504) (dec_false fact2505) (dec_false fact2506) (dec_false
    fact2507) (dec_false fact2508) (dec_true fact2509) (dec_true fact2510) (dec_true fact2511)

/-- Existence of the indicated topological profile. -/
theorem existsRow1333 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797505 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.KirchSpace))), inferInstance, realises1333⟩
-- 110000000011010000100000000111: wedge(opc-hewitt-condensed-bernstein-cone, opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1334 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase))) :=
    ⟨fact2512, fact2513, fact2515, fact2517, fact2519, fact2520, fact2522, fact2523, fact2524,
    fact2526, fact2527, fact2528, fact2529, fact2530, fact2531, fact2532, fact2533, fact2534,
    fact2535, fact2536, fact2538, fact2540, fact2542, fact2544, fact2546, fact2548, fact2550,
    fact2551, fact2552, fact2553⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1334 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittCondensedBernsteinCone) (TopologyByExample.OpcHewittTelophase)) =
    (fun i ↦ (939797507 : Nat).testBit i.val) :=
  Core.mk_realises 939797507 (dec_true fact2512) (dec_true fact2513) (dec_false fact2515)
    (dec_false fact2517) (dec_false fact2519) (dec_false fact2520) (dec_false fact2522) (dec_false
    fact2523) (dec_false fact2524) (dec_false fact2526) (dec_true fact2527) (dec_true fact2528)
    (dec_false fact2529) (dec_true fact2530) (dec_false fact2531) (dec_false fact2532) (dec_false
    fact2533) (dec_false fact2534) (dec_true fact2535) (dec_false fact2536) (dec_false fact2538)
    (dec_false fact2540) (dec_false fact2542) (dec_false fact2544) (dec_false fact2546) (dec_false
    fact2548) (dec_false fact2550) (dec_true fact2551) (dec_true fact2552) (dec_true fact2553)

/-- Existence of the indicated topological profile. -/
theorem existsRow1334 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939797507 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittCondensedBernsteinCone)
    (TopologyByExample.OpcHewittTelophase)), inferInstance, realises1334⟩
-- 000000000011110000100000000111: product(indiscrete-pair, opc-hewitt-condensed-bernstein-cone)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1339 : (¬(T0Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T1Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T2Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(T25Space ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(RegularSpace ((WithTopology Bool ⊤)
    × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(CompletelyRegularSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(NormalSpace ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone))))
    ∧ (¬(CompletelyNormalSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(PerfectlyNormalSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (PreconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (TopologyByExample.PathPreconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (TopologyByExample.ArcConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (LocallyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (¬(LocallyPathConnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.StronglyConnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(TotallyDisconnectedSpace
    ((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TotallySeparatedSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(ZeroDimensionalSpace ((WithTopology
    Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧ (¬(DiscreteTopology ((WithTopology
    Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (CompactSpace ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone))) ∧ (ParacompactSpace ((WithTopology Bool
    ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone))) := ⟨fact2555, fact2556, fact2557,
    fact2558, fact2559, fact2560, fact2561, fact2562, fact2563, fact2564, fact2565, fact2566,
    fact2567, fact2568, fact2569, fact2570, fact2572, fact2573, fact2574, fact2575, fact2576,
    fact2577, fact2578, fact2579, fact2580, fact2581, fact2582, fact2583, fact2584, fact2585⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1339 : Core.studyRow ((WithTopology Bool ⊤) ×
    (TopologyByExample.OpcHewittCondensedBernsteinCone)) = (fun i ↦ (939801600 : Nat).testBit
    i.val) :=
  Core.mk_realises 939801600 (dec_false fact2555) (dec_false fact2556) (dec_false fact2557)
    (dec_false fact2558) (dec_false fact2559) (dec_false fact2560) (dec_false fact2561) (dec_false
    fact2562) (dec_false fact2563) (dec_false fact2564) (dec_true fact2565) (dec_true fact2566)
    (dec_true fact2567) (dec_true fact2568) (dec_false fact2569) (dec_false fact2570) (dec_false
    fact2572) (dec_false fact2573) (dec_true fact2574) (dec_false fact2575) (dec_false fact2576)
    (dec_false fact2577) (dec_false fact2578) (dec_false fact2579) (dec_false fact2580) (dec_false
    fact2581) (dec_false fact2582) (dec_true fact2583) (dec_true fact2584) (dec_true fact2585)

/-- Existence of the indicated topological profile. -/
theorem existsRow1339 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801600 : Nat).testBit i.val) :=
  ⟨((WithTopology Bool ⊤) × (TopologyByExample.OpcHewittCondensedBernsteinCone)), inferInstance,
    realises1339⟩
-- 100000000011110000100000000111: wedge(overlapping-interval, open-extension(long-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1340 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay)))) := ⟨fact2586,
    fact2587, fact2588, fact2589, fact2590, fact2591, fact2592, fact2593, fact2594, fact2595,
    fact2596, fact2597, fact2598, fact2599, fact2600, fact2601, fact2603, fact2602, fact2604,
    fact2605, fact2606, fact2607, fact2608, fact2609, fact2610, fact2611, fact2612, fact2613,
    fact2614, fact2615⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1340 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OverlappingInterval) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.OpenLongRay))) = (fun i ↦ (939801601 : Nat).testBit i.val) :=
  Core.mk_realises 939801601 (dec_true fact2586) (dec_false fact2587) (dec_false fact2588)
    (dec_false fact2589) (dec_false fact2590) (dec_false fact2591) (dec_false fact2592) (dec_false
    fact2593) (dec_false fact2594) (dec_false fact2595) (dec_true fact2596) (dec_true fact2597)
    (dec_true fact2598) (dec_true fact2599) (dec_false fact2600) (dec_false fact2601) (dec_false
    fact2603) (dec_false fact2602) (dec_true fact2604) (dec_false fact2605) (dec_false fact2606)
    (dec_false fact2607) (dec_false fact2608) (dec_false fact2609) (dec_false fact2610) (dec_false
    fact2611) (dec_false fact2612) (dec_true fact2613) (dec_true fact2614) (dec_true fact2615)

/-- Existence of the indicated topological profile. -/
theorem existsRow1340 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801601 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OverlappingInterval)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.OpenLongRay))), inferInstance,
    realises1340⟩
-- 110000000011110000100000000111: opc-hewitt-condensed-bernstein-cone

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1341 : (T0Space TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (T1Space
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (¬(T2Space
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(T25Space
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(RegularSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(NormalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (PreconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (LocallyConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OpcHewittCondensedBernsteinCone)
    ∧ (CompactSpace TopologyByExample.OpcHewittCondensedBernsteinCone) ∧ (ParacompactSpace
    TopologyByExample.OpcHewittCondensedBernsteinCone) := ⟨fact1562, fact1565, fact2514, fact2516,
    fact2518, Shared00.fact743, fact2521, Shared00.fact740, Shared00.fact725, fact2525,
    Shared00.fact727, Shared00.fact742, Shared00.fact716, Shared00.fact736, Shared00.fact737,
    fact1586, fact2616, fact1590, Shared00.fact726, fact1589, fact2537, fact2539, fact2541,
    fact2543, fact2545, fact2547, fact2549, Shared00.fact730, Shared00.fact717, Shared00.fact741⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1341 : Core.studyRow (TopologyByExample.OpcHewittCondensedBernsteinCone) = (fun i
    ↦ (939801603 : Nat).testBit i.val) :=
  Core.mk_realises 939801603 (dec_true fact1562) (dec_true fact1565) (dec_false fact2514)
    (dec_false fact2516) (dec_false fact2518) (dec_false Shared00.fact743) (dec_false fact2521)
    (dec_false Shared00.fact740) (dec_false Shared00.fact725) (dec_false fact2525) (dec_true
    Shared00.fact727) (dec_true Shared00.fact742) (dec_true Shared00.fact716) (dec_true
    Shared00.fact736) (dec_false Shared00.fact737) (dec_false fact1586) (dec_false fact2616)
    (dec_false fact1590) (dec_true Shared00.fact726) (dec_false fact1589) (dec_false fact2537)
    (dec_false fact2539) (dec_false fact2541) (dec_false fact2543) (dec_false fact2545) (dec_false
    fact2547) (dec_false fact2549) (dec_true Shared00.fact730) (dec_true Shared00.fact717)
    (dec_true Shared00.fact741)

/-- Existence of the indicated topological profile. -/
theorem existsRow1341 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801603 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpcHewittCondensedBernsteinCone), inferInstance, realises1341⟩
-- 000000010011110000100000000111: open-extension(uniform-cone(omega-one-tail-kirch-indiscrete))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1342 : (¬(T0Space (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T1Space
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T2Space
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(T25Space
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(RegularSpace (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (NormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (PreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧
    (CompactSpace (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) ∧ (ParacompactSpace
    (TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete)))) := ⟨fact2617, fact2619, fact2620, fact2621,
    fact2622, fact2623, fact2624, fact2625, fact2626, fact2627, fact2628, fact2629, fact2630,
    fact2631, fact2632, fact2633, fact2634, fact2635, fact2636, fact2637, fact2638, fact2639,
    fact2640, fact2641, fact2642, fact2643, fact2644, fact2646, fact2647, fact2648⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1342 : Core.studyRow (TopologyByExample.OpenExtension
    (TopologyByExample.UniformCone (TopologyByExample.OmegaOneTailKirchIndiscrete))) = (fun i ↦
    (939801728 : Nat).testBit i.val) :=
  Core.mk_realises 939801728 (dec_false fact2617) (dec_false fact2619) (dec_false fact2620)
    (dec_false fact2621) (dec_false fact2622) (dec_false fact2623) (dec_false fact2624) (dec_true
    fact2625) (dec_false fact2626) (dec_false fact2627) (dec_true fact2628) (dec_true fact2629)
    (dec_true fact2630) (dec_true fact2631) (dec_false fact2632) (dec_false fact2633) (dec_false
    fact2634) (dec_false fact2635) (dec_true fact2636) (dec_false fact2637) (dec_false fact2638)
    (dec_false fact2639) (dec_false fact2640) (dec_false fact2641) (dec_false fact2642) (dec_false
    fact2643) (dec_false fact2644) (dec_true fact2646) (dec_true fact2647) (dec_true fact2648)

/-- Existence of the indicated topological profile. -/
theorem existsRow1342 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939801728 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpenExtension (TopologyByExample.UniformCone
    (TopologyByExample.OmegaOneTailKirchIndiscrete))), inferInstance, realises1342⟩
-- 110000000011011000100000000111: wedge(opc-hewitt-star-doubled-circle, opc-hewitt-telophase)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1348 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.OpcHewittTelophase))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.OpcHewittTelophase)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase))) :=
    ⟨fact2649, fact2650, fact2651, fact2652, fact2653, fact2654, fact2655, fact2656, fact2657,
    fact2658, fact2659, fact2660, fact2661, fact2662, fact2663, fact2664, fact2665, fact2666,
    fact2667, fact2668, fact2669, fact2670, fact2671, fact2672, fact2673, fact2674, fact2675,
    fact2676, fact2677, fact2678⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1348 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittStarDoubledCircle) (TopologyByExample.OpcHewittTelophase)) = (fun i
    ↦ (939813891 : Nat).testBit i.val) :=
  Core.mk_realises 939813891 (dec_true fact2649) (dec_true fact2650) (dec_false fact2651)
    (dec_false fact2652) (dec_false fact2653) (dec_false fact2654) (dec_false fact2655) (dec_false
    fact2656) (dec_false fact2657) (dec_false fact2658) (dec_true fact2659) (dec_true fact2660)
    (dec_false fact2661) (dec_true fact2662) (dec_true fact2663) (dec_false fact2664) (dec_false
    fact2665) (dec_false fact2666) (dec_true fact2667) (dec_false fact2668) (dec_false fact2669)
    (dec_false fact2670) (dec_false fact2671) (dec_false fact2672) (dec_false fact2673) (dec_false
    fact2674) (dec_false fact2675) (dec_true fact2676) (dec_true fact2677) (dec_true fact2678)

/-- Existence of the indicated topological profile. -/
theorem existsRow1348 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939813891 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittStarDoubledCircle)
    (TopologyByExample.OpcHewittTelophase)), inferInstance, realises1348⟩
-- 000000000011111000100000000111: wedge( open-extension( indiscrete-loop-blowup( continuum-cube)),
--   overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1353 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval))) := ⟨fact2681, fact2684, fact2686, fact2688, fact2690,
    fact2692, fact2694, fact2695, fact2697, fact2699, fact2701, fact2703, fact2705, fact2707,
    fact2709, fact2711, fact2712, fact2713, fact2715, fact2717, fact2719, fact2721, fact2723,
    fact2725, fact2727, fact2729, fact2731, fact2734, fact2736, fact2738⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1353 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ContinuumCube))) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (939817984 : Nat).testBit i.val) :=
  Core.mk_realises 939817984 (dec_false fact2681) (dec_false fact2684) (dec_false fact2686)
    (dec_false fact2688) (dec_false fact2690) (dec_false fact2692) (dec_false fact2694) (dec_false
    fact2695) (dec_false fact2697) (dec_false fact2699) (dec_true fact2701) (dec_true fact2703)
    (dec_true fact2705) (dec_true fact2707) (dec_true fact2709) (dec_false fact2711) (dec_false
    fact2712) (dec_false fact2713) (dec_true fact2715) (dec_false fact2717) (dec_false fact2719)
    (dec_false fact2721) (dec_false fact2723) (dec_false fact2725) (dec_false fact2727) (dec_false
    fact2729) (dec_false fact2731) (dec_true fact2734) (dec_true fact2736) (dec_true fact2738)

/-- Existence of the indicated topological profile. -/
theorem existsRow1353 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939817984 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ContinuumCube)))
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1353⟩
-- 110000000011111000100000000111: opc-hewitt-star-doubled-circle

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1355 : (T0Space TopologyByExample.OpcHewittStarDoubledCircle) ∧ (T1Space
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (¬(T2Space
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(T25Space
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OpcHewittStarDoubledCircle))
    ∧ (¬(RegularSpace TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(NormalSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (PreconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (LocallyConnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittStarDoubledCircle)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.OpcHewittStarDoubledCircle))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.OpcHewittStarDoubledCircle) ∧
    (CompactSpace TopologyByExample.OpcHewittStarDoubledCircle) ∧ (ParacompactSpace
    TopologyByExample.OpcHewittStarDoubledCircle) := ⟨Shared02.fact787, Shared02.fact788,
    Shared02.fact743, Shared02.fact766, Shared02.fact767, Shared02.fact781, Shared02.fact759,
    Shared02.fact772, Shared02.fact754, Shared02.fact777, Shared02.fact761, Shared02.fact774,
    Shared02.fact740, Shared02.fact771, Shared02.fact770, Shared02.fact769, fact2739, fact1761,
    Shared02.fact760, Shared02.fact792, Shared02.fact789, Shared02.fact794, Shared02.fact796,
    Shared02.fact786, Shared02.fact765, Shared02.fact744, Shared02.fact745, Shared02.fact764,
    Shared02.fact741, Shared02.fact773⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1355 : Core.studyRow (TopologyByExample.OpcHewittStarDoubledCircle) = (fun i ↦
    (939817987 : Nat).testBit i.val) :=
  Core.mk_realises 939817987 (dec_true Shared02.fact787) (dec_true Shared02.fact788) (dec_false
    Shared02.fact743) (dec_false Shared02.fact766) (dec_false Shared02.fact767) (dec_false
    Shared02.fact781) (dec_false Shared02.fact759) (dec_false Shared02.fact772) (dec_false
    Shared02.fact754) (dec_false Shared02.fact777) (dec_true Shared02.fact761) (dec_true
    Shared02.fact774) (dec_true Shared02.fact740) (dec_true Shared02.fact771) (dec_true
    Shared02.fact770) (dec_false Shared02.fact769) (dec_false fact2739) (dec_false fact1761)
    (dec_true Shared02.fact760) (dec_false Shared02.fact792) (dec_false Shared02.fact789)
    (dec_false Shared02.fact794) (dec_false Shared02.fact796) (dec_false Shared02.fact786)
    (dec_false Shared02.fact765) (dec_false Shared02.fact744) (dec_false Shared02.fact745)
    (dec_true Shared02.fact764) (dec_true Shared02.fact741) (dec_true Shared02.fact773)

/-- Existence of the indicated topological profile. -/
theorem existsRow1355 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939817987 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpcHewittStarDoubledCircle), inferInstance, realises1355⟩
-- 000000000011011100100000000111: wedge(opc-hewitt-telophase, open-extension(double-pointed-reals))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1360 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤)))) := ⟨fact2740, fact2741, fact2742, fact2743, fact2744, fact2745, fact2746, fact2747,
    fact2748, fact2749, fact2750, fact2751, fact2752, fact2753, fact2754, fact2755, fact2756,
    fact2757, fact2758, fact2759, fact2760, fact2761, fact2762, fact2763, fact2764, fact2765,
    fact2766, fact2767, fact2768, fact2769⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1360 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OpenExtension (ℝ × WithTopology Bool
    ⊤))) = (fun i ↦ (939846656 : Nat).testBit i.val) :=
  Core.mk_realises 939846656 (dec_false fact2740) (dec_false fact2741) (dec_false fact2742)
    (dec_false fact2743) (dec_false fact2744) (dec_false fact2745) (dec_false fact2746) (dec_false
    fact2747) (dec_false fact2748) (dec_false fact2749) (dec_true fact2750) (dec_true fact2751)
    (dec_false fact2752) (dec_true fact2753) (dec_true fact2754) (dec_true fact2755) (dec_false
    fact2756) (dec_false fact2757) (dec_true fact2758) (dec_false fact2759) (dec_false fact2760)
    (dec_false fact2761) (dec_false fact2762) (dec_false fact2763) (dec_false fact2764) (dec_false
    fact2765) (dec_false fact2766) (dec_true fact2767) (dec_true fact2768) (dec_true fact2769)

/-- Existence of the indicated topological profile. -/
theorem existsRow1360 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939846656 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OpenExtension (ℝ × WithTopology Bool ⊤))), inferInstance, realises1360⟩
-- 100000000011011100100000000111: wedge(opc-hewitt-telophase, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1361 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval))) := ⟨fact2770, fact2771, fact2772, fact2773, fact2774,
    fact2775, fact2776, fact2777, fact2778, fact2779, fact2780, fact2781, fact2782, fact2783,
    fact2784, fact2785, fact2786, fact2787, fact2788, fact2789, fact2790, fact2791, fact2792,
    fact2793, fact2794, fact2795, fact2796, fact2797, fact2798, fact2799⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1361 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpcHewittTelophase) (TopologyByExample.OverlappingInterval)) = (fun i ↦
    (939846657 : Nat).testBit i.val) :=
  Core.mk_realises 939846657 (dec_true fact2770) (dec_false fact2771) (dec_false fact2772)
    (dec_false fact2773) (dec_false fact2774) (dec_false fact2775) (dec_false fact2776) (dec_false
    fact2777) (dec_false fact2778) (dec_false fact2779) (dec_true fact2780) (dec_true fact2781)
    (dec_false fact2782) (dec_true fact2783) (dec_true fact2784) (dec_true fact2785) (dec_false
    fact2786) (dec_false fact2787) (dec_true fact2788) (dec_false fact2789) (dec_false fact2790)
    (dec_false fact2791) (dec_false fact2792) (dec_false fact2793) (dec_false fact2794) (dec_false
    fact2795) (dec_false fact2796) (dec_true fact2797) (dec_true fact2798) (dec_true fact2799)

/-- Existence of the indicated topological profile. -/
theorem existsRow1361 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939846657 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpcHewittTelophase)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1361⟩
-- 110000000011011100100000000111: opc-hewitt-telophase

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1362 : (T0Space TopologyByExample.OpcHewittTelophase) ∧ (T1Space
    TopologyByExample.OpcHewittTelophase) ∧ (¬(T2Space TopologyByExample.OpcHewittTelophase)) ∧
    (¬(T25Space TopologyByExample.OpcHewittTelophase)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OpcHewittTelophase)) ∧
    (¬(RegularSpace TopologyByExample.OpcHewittTelophase)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(NormalSpace TopologyByExample.OpcHewittTelophase))
    ∧ (¬(CompletelyNormalSpace TopologyByExample.OpcHewittTelophase)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (PreconnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (LocallyConnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OpcHewittTelophase)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OpcHewittTelophase) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(DiscreteTopology
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OpcHewittTelophase)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OpcHewittTelophase) ∧ (CompactSpace TopologyByExample.OpcHewittTelophase) ∧
    (ParacompactSpace TopologyByExample.OpcHewittTelophase) := ⟨fact1380, fact1383, fact1386,
    fact1388, fact1390, fact1392, fact1394, fact1396, fact1398, fact1400, fact1403, fact1408,
    fact1411, fact1581, fact1407, fact1406, fact2800, fact2801, fact1402, fact1429, fact1431,
    fact1433, fact1435, fact1437, fact1439, fact1441, fact1443, fact1448, fact1445, fact1453⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1362 : Core.studyRow (TopologyByExample.OpcHewittTelophase) = (fun i ↦ (939846659
    : Nat).testBit i.val) :=
  Core.mk_realises 939846659 (dec_true fact1380) (dec_true fact1383) (dec_false fact1386)
    (dec_false fact1388) (dec_false fact1390) (dec_false fact1392) (dec_false fact1394) (dec_false
    fact1396) (dec_false fact1398) (dec_false fact1400) (dec_true fact1403) (dec_true fact1408)
    (dec_false fact1411) (dec_true fact1581) (dec_true fact1407) (dec_true fact1406) (dec_false
    fact2800) (dec_false fact2801) (dec_true fact1402) (dec_false fact1429) (dec_false fact1431)
    (dec_false fact1433) (dec_false fact1435) (dec_false fact1437) (dec_false fact1439) (dec_false
    fact1441) (dec_false fact1443) (dec_true fact1448) (dec_true fact1445) (dec_true fact1453)

/-- Existence of the indicated topological profile. -/
theorem existsRow1362 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939846659 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OpcHewittTelophase), inferInstance, realises1362⟩
-- 100000000011111100100000000111: overlapping-interval

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1364 : (T0Space TopologyByExample.OverlappingInterval) ∧ (¬(T1Space
    TopologyByExample.OverlappingInterval)) ∧ (¬(T2Space TopologyByExample.OverlappingInterval)) ∧
    (¬(T25Space TopologyByExample.OverlappingInterval)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.OverlappingInterval)) ∧
    (¬(RegularSpace TopologyByExample.OverlappingInterval)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(NormalSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.OverlappingInterval)) ∧ (PreconnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (LocallyConnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (LocallyPathConnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.OverlappingInterval)) ∧ (TopologyByExample.StronglyConnectedSpace
    TopologyByExample.OverlappingInterval) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(DiscreteTopology
    TopologyByExample.OverlappingInterval)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.OverlappingInterval)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.OverlappingInterval)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.OverlappingInterval) ∧ (CompactSpace TopologyByExample.OverlappingInterval) ∧
    (ParacompactSpace TopologyByExample.OverlappingInterval) := ⟨Shared01.fact755,
    Shared01.fact764, Shared01.fact765, Shared01.fact769, Shared01.fact754, Shared01.fact738,
    Shared01.fact745, Shared01.fact761, Shared01.fact744, Shared01.fact763, Shared01.fact747,
    Shared01.fact746, Shared01.fact729, Shared01.fact759, Shared01.fact760, Shared01.fact730,
    Shared01.fact735, Shared01.fact758, Shared01.fact752, Shared01.fact767, Shared01.fact766,
    Shared01.fact768, Shared01.fact770, Shared01.fact733, Shared01.fact734, Shared01.fact739,
    Shared01.fact740, Shared01.fact750, Shared01.fact736, Shared01.fact762⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1364 : Core.studyRow (TopologyByExample.OverlappingInterval) = (fun i ↦ (939850753
    : Nat).testBit i.val) :=
  Core.mk_realises 939850753 (dec_true Shared01.fact755) (dec_false Shared01.fact764) (dec_false
    Shared01.fact765) (dec_false Shared01.fact769) (dec_false Shared01.fact754) (dec_false
    Shared01.fact738) (dec_false Shared01.fact745) (dec_false Shared01.fact761) (dec_false
    Shared01.fact744) (dec_false Shared01.fact763) (dec_true Shared01.fact747) (dec_true
    Shared01.fact746) (dec_true Shared01.fact729) (dec_true Shared01.fact759) (dec_true
    Shared01.fact760) (dec_true Shared01.fact730) (dec_false Shared01.fact735) (dec_false
    Shared01.fact758) (dec_true Shared01.fact752) (dec_false Shared01.fact767) (dec_false
    Shared01.fact766) (dec_false Shared01.fact768) (dec_false Shared01.fact770) (dec_false
    Shared01.fact733) (dec_false Shared01.fact734) (dec_false Shared01.fact739) (dec_false
    Shared01.fact740) (dec_true Shared01.fact750) (dec_true Shared01.fact736) (dec_true
    Shared01.fact762)

/-- Existence of the indicated topological profile. -/
theorem existsRow1364 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939850753 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.OverlappingInterval), inferInstance, realises1364⟩
-- 100000000010000011100000000111: wedge(sierpinski-space, opc-rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1371 : (T0Space (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (Prop)
    (OnePoint ℚ)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(NormalSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint
    ℚ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (OnePoint ℚ)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint
    ℚ)))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))))
    ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (OnePoint ℚ)))) ∧ (TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (Prop) (OnePoint ℚ))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) ∧
    (TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint
    ℚ))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (Prop) (OnePoint ℚ)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (Prop)
    (OnePoint ℚ)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint
    ℚ)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))))
    ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))))
    ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (Prop)
    (OnePoint ℚ)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ))) := ⟨fact2802, fact2803, fact2804,
    fact2805, fact2806, fact2807, fact2808, fact2809, fact2810, fact2811, fact2812, fact2813,
    fact2814, fact2815, fact2816, fact2817, fact2819, fact2818, fact2820, fact2821, fact2822,
    fact2823, fact2824, fact2825, fact2826, fact2827, fact2828, fact2829, fact2830, fact2831⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1371 : Core.studyRow (TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)) =
    (fun i ↦ (939983873 : Nat).testBit i.val) :=
  Core.mk_realises 939983873 (dec_true fact2802) (dec_false fact2803) (dec_false fact2804)
    (dec_false fact2805) (dec_false fact2806) (dec_false fact2807) (dec_false fact2808) (dec_false
    fact2809) (dec_false fact2810) (dec_false fact2811) (dec_true fact2812) (dec_false fact2813)
    (dec_false fact2814) (dec_false fact2815) (dec_false fact2816) (dec_false fact2817) (dec_true
    fact2819) (dec_true fact2818) (dec_true fact2820) (dec_false fact2821) (dec_false fact2822)
    (dec_false fact2823) (dec_false fact2824) (dec_false fact2825) (dec_false fact2826) (dec_false
    fact2827) (dec_false fact2828) (dec_true fact2829) (dec_true fact2830) (dec_true fact2831)

/-- Existence of the indicated topological profile. -/
theorem existsRow1371 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939983873 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (Prop) (OnePoint ℚ)), inferInstance, realises1371⟩
-- 110000000010000011110000000111: opc-rationals

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1395 : (T0Space (OnePoint ℚ)) ∧ (T1Space (OnePoint ℚ)) ∧ (¬(T2Space (OnePoint ℚ)))
    ∧ (¬(T25Space (OnePoint ℚ))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (OnePoint ℚ))) ∧
    (¬(RegularSpace (OnePoint ℚ))) ∧ (¬(CompletelyRegularSpace (OnePoint ℚ))) ∧ (¬(NormalSpace
    (OnePoint ℚ))) ∧ (¬(CompletelyNormalSpace (OnePoint ℚ))) ∧ (¬(PerfectlyNormalSpace (OnePoint
    ℚ))) ∧ (PreconnectedSpace (OnePoint ℚ)) ∧ (¬(TopologyByExample.PathPreconnectedSpace (OnePoint
    ℚ))) ∧ (¬(TopologyByExample.ArcConnectedSpace (OnePoint ℚ))) ∧ (¬(LocallyConnectedSpace
    (OnePoint ℚ))) ∧ (¬(LocallyPathConnectedSpace (OnePoint ℚ))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint ℚ))) ∧
    (TopologyByExample.BiconnectedSpace (OnePoint ℚ)) ∧ (TopologyByExample.HasDispersionPoint
    (OnePoint ℚ)) ∧ (TopologyByExample.StronglyConnectedSpace (OnePoint ℚ)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (OnePoint ℚ)) ∧ (¬(TotallyDisconnectedSpace
    (OnePoint ℚ))) ∧ (¬(TotallySeparatedSpace (OnePoint ℚ))) ∧ (¬(ZeroDimensionalSpace (OnePoint
    ℚ))) ∧ (¬(TopologyByExample.ScatteredSpace (OnePoint ℚ))) ∧ (¬(DiscreteTopology (OnePoint ℚ)))
    ∧ (¬(TopologicalSpace.MetrizableSpace (OnePoint ℚ))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (OnePoint ℚ))) ∧
    (TopologyByExample.CountablyMetacompactSpace (OnePoint ℚ)) ∧ (CompactSpace (OnePoint ℚ)) ∧
    (ParacompactSpace (OnePoint ℚ)) := ⟨Shared03.fact806, Shared03.fact767, Shared03.fact807,
    Shared03.fact772, Shared03.fact773, Shared03.fact801, Shared03.fact764, Shared03.fact762,
    Shared03.fact763, Shared03.fact799, Shared03.fact766, Shared03.fact798, Shared03.fact753,
    Shared03.fact795, Shared03.fact792, Shared03.fact793, fact2832, Shared03.fact787,
    Shared03.fact765, Shared03.fact809, Shared03.fact808, Shared03.fact810, Shared03.fact811,
    Shared03.fact805, Shared03.fact771, Shared03.fact756, Shared03.fact757, Shared03.fact769,
    Shared03.fact754, Shared03.fact796⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1395 : Core.studyRow (OnePoint ℚ) = (fun i ↦ (940508163 : Nat).testBit i.val) :=
  Core.mk_realises 940508163 (dec_true Shared03.fact806) (dec_true Shared03.fact767) (dec_false
    Shared03.fact807) (dec_false Shared03.fact772) (dec_false Shared03.fact773) (dec_false
    Shared03.fact801) (dec_false Shared03.fact764) (dec_false Shared03.fact762) (dec_false
    Shared03.fact763) (dec_false Shared03.fact799) (dec_true Shared03.fact766) (dec_false
    Shared03.fact798) (dec_false Shared03.fact753) (dec_false Shared03.fact795) (dec_false
    Shared03.fact792) (dec_false Shared03.fact793) (dec_true fact2832) (dec_true Shared03.fact787)
    (dec_true Shared03.fact765) (dec_true Shared03.fact809) (dec_false Shared03.fact808) (dec_false
    Shared03.fact810) (dec_false Shared03.fact811) (dec_false Shared03.fact805) (dec_false
    Shared03.fact771) (dec_false Shared03.fact756) (dec_false Shared03.fact757) (dec_true
    Shared03.fact769) (dec_true Shared03.fact754) (dec_true Shared03.fact796)

/-- Existence of the indicated topological profile. -/
theorem existsRow1395 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940508163 : Nat).testBit i.val) :=
  ⟨(OnePoint ℚ), inferInstance, realises1395⟩
-- 111111111111111111111111111111: one-point-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1447 : (T0Space Unit) ∧ (T1Space Unit) ∧ (T2Space Unit) ∧ (T25Space Unit) ∧
    (TopologyByExample.FunctionallyHausdorffSpace Unit) ∧ (RegularSpace Unit) ∧
    (CompletelyRegularSpace Unit) ∧ (NormalSpace Unit) ∧ (CompletelyNormalSpace Unit) ∧
    (PerfectlyNormalSpace Unit) ∧ (PreconnectedSpace Unit) ∧
    (TopologyByExample.PathPreconnectedSpace Unit) ∧ (TopologyByExample.ArcConnectedSpace Unit) ∧
    (LocallyConnectedSpace Unit) ∧ (LocallyPathConnectedSpace Unit) ∧
    (TopologyByExample.LocallyArcConnectedSpace Unit) ∧ (TopologyByExample.BiconnectedSpace Unit) ∧
    (TopologyByExample.HasDispersionPoint Unit) ∧ (TopologyByExample.StronglyConnectedSpace Unit) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace Unit) ∧ (TotallyDisconnectedSpace Unit) ∧
    (TotallySeparatedSpace Unit) ∧ (ZeroDimensionalSpace Unit) ∧ (TopologyByExample.ScatteredSpace
    Unit) ∧ (DiscreteTopology Unit) ∧ (TopologicalSpace.MetrizableSpace Unit) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace Unit) ∧
    (TopologyByExample.CountablyMetacompactSpace Unit) ∧ (CompactSpace Unit) ∧ (ParacompactSpace
    Unit) := ⟨fact2834, fact2837, fact2836, fact2842, fact2843, fact2845, fact2846, fact2850,
    fact2853, fact2852, fact2854, fact2856, fact2857, fact2858, fact2859, fact2860, fact2861,
    fact2863, fact2864, fact2865, fact2867, fact2841, fact2840, fact2868, fact2839, fact2844,
    fact2869, fact2870, fact2849, fact2871⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1447 : Core.studyRow (Unit) = (fun i ↦ (1073741823 : Nat).testBit i.val) :=
  Core.mk_realises 1073741823 (dec_true fact2834) (dec_true fact2837) (dec_true fact2836) (dec_true
    fact2842) (dec_true fact2843) (dec_true fact2845) (dec_true fact2846) (dec_true fact2850)
    (dec_true fact2853) (dec_true fact2852) (dec_true fact2854) (dec_true fact2856) (dec_true
    fact2857) (dec_true fact2858) (dec_true fact2859) (dec_true fact2860) (dec_true fact2861)
    (dec_true fact2863) (dec_true fact2864) (dec_true fact2865) (dec_true fact2867) (dec_true
    fact2841) (dec_true fact2840) (dec_true fact2868) (dec_true fact2839) (dec_true fact2844)
    (dec_true fact2869) (dec_true fact2870) (dec_true fact2849) (dec_true fact2871)

/-- Existence of the indicated topological profile. -/
theorem existsRow1447 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1073741823 : Nat).testBit i.val) :=
  ⟨(Unit), inferInstance, realises1447⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard11
