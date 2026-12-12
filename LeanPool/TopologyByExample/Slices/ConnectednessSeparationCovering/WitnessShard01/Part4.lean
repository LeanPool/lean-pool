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
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeParacompactProfiles
public import LeanPool.TopologyByExample.Spaces.BiconnectedBridgeProfiles
public import LeanPool.TopologyByExample.Spaces.BingPart02
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.CircleTwoOrigins
public import LeanPool.TopologyByExample.Spaces.ClosureComplementOriginal
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CollapsedBernstein
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalProperties
public import LeanPool.TopologyByExample.Spaces.DeletedOrdinalSquare
public import LeanPool.TopologyByExample.Spaces.DeletedTychonoffPlank
public import LeanPool.TopologyByExample.Spaces.DiscreteSourceCardinalities
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanPowerNormal
public import LeanPool.TopologyByExample.Spaces.FranklinRajagopalanSums
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
public import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.IntegerBroom
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Spaces.LeftRay
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.LongLine
public import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.MisraPart03
public import LeanPool.TopologyByExample.Spaces.MisraPart04
public import LeanPool.TopologyByExample.Spaces.MisraPart05
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.OpenNatBernsteinIndiscrete
public import LeanPool.TopologyByExample.Spaces.OpenNatIndiscreteLoopCube
public import LeanPool.TopologyByExample.Spaces.OverlappingInterval
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Spaces.PuncturedFanUltrafilterAttachment
public import LeanPool.TopologyByExample.Spaces.RadialPlane
public import LeanPool.TopologyByExample.Spaces.RayExtensionBernsteinCone
public import LeanPool.TopologyByExample.Spaces.RealLine
public import LeanPool.TopologyByExample.Spaces.RightOrderOmegaOneTailSpaces
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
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
import LeanPool.TopologyByExample.Theorems.DoubledCircleArcs
import LeanPool.TopologyByExample.Theorems.Dowker
import LeanPool.TopologyByExample.Theorems.ExcludedPointTopologies
import LeanPool.TopologyByExample.Theorems.FilterAttachment
import LeanPool.TopologyByExample.Theorems.FortSpaces
import LeanPool.TopologyByExample.Theorems.FortissimoSpaces
import LeanPool.TopologyByExample.Theorems.FullNormality
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.HewittRealcompactification
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupBoost
import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
import LeanPool.TopologyByExample.Theorems.IndependentLinkedMatrix
import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.IndiscreteCardinality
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
public import LeanPool.TopologyByExample.Slices.ConnectednessSeparationCovering.WitnessShard01.Part3

/-! # Witness spaces for the topology profile table -/

open Set Filter Topology Cardinal

@[expose] public section

namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01

open TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Core

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness788 : (T0Space TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (T1Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (T2Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (T25Space
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧
    (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew))
    ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew)
    ∧ (¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedCorkscrew)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedCorkscrew)) := ⟨fact1151, fact1150, fact1149, fact1153,
    fact1152, fact1154, fact1155, fact1157, fact1158, fact1159, fact1161, fact1166, fact1167,
    fact1168, fact1169, fact1172, fact1160, fact1163, fact1173, fact1162, fact1174, fact1175,
    fact1176, fact1177, fact1171, fact1179, fact1180, fact1181, fact1182, fact1178⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises788 : Core.studyRow (TopologyByExample.BridgeProfiles.DeletedCorkscrew) = (fun i ↦
    (134808639 : Nat).testBit i.val) :=
  Core.mk_realises 134808639 (dec_true fact1151) (dec_true fact1150) (dec_true fact1149) (dec_true
    fact1153) (dec_true fact1152) (dec_true fact1154) (dec_false fact1155) (dec_false fact1157)
    (dec_false fact1158) (dec_false fact1159) (dec_true fact1161) (dec_false fact1166) (dec_false
    fact1167) (dec_false fact1168) (dec_false fact1169) (dec_false fact1172) (dec_true fact1160)
    (dec_false fact1163) (dec_false fact1173) (dec_true fact1162) (dec_false fact1174) (dec_false
    fact1175) (dec_false fact1176) (dec_false fact1177) (dec_false fact1171) (dec_false fact1179)
    (dec_false fact1180) (dec_true fact1181) (dec_false fact1182) (dec_false fact1178)

/-- Existence of the indicated topological profile. -/
theorem existsRow788 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808639 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.DeletedCorkscrew), inferInstance, realises788⟩
-- 111111100010000010010000000100: bridge-tree-deleted-plank

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness789 : (T0Space TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (T1Space
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (T2Space
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (T25Space
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (¬(NormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BridgeProfiles.DeletedPlank)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(DiscreteTopology TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.BridgeProfiles.DeletedPlank))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.BridgeProfiles.DeletedPlank) ∧
    (¬(CompactSpace TopologyByExample.BridgeProfiles.DeletedPlank)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.DeletedPlank)) := ⟨fact1185, fact1184, fact1183, fact1188,
    fact1189, fact1187, fact1186, fact1190, fact1191, fact1192, fact1194, fact1199, fact1200,
    fact1201, fact1202, fact1205, fact1193, fact1196, fact1208, fact1195, fact1209, fact1210,
    fact1211, fact1212, fact1204, fact1214, fact1215, fact1216, fact1206, fact1213⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises789 : Core.studyRow (TopologyByExample.BridgeProfiles.DeletedPlank) = (fun i ↦
    (134808703 : Nat).testBit i.val) :=
  Core.mk_realises 134808703 (dec_true fact1185) (dec_true fact1184) (dec_true fact1183) (dec_true
    fact1188) (dec_true fact1189) (dec_true fact1187) (dec_true fact1186) (dec_false fact1190)
    (dec_false fact1191) (dec_false fact1192) (dec_true fact1194) (dec_false fact1199) (dec_false
    fact1200) (dec_false fact1201) (dec_false fact1202) (dec_false fact1205) (dec_true fact1193)
    (dec_false fact1196) (dec_false fact1208) (dec_true fact1195) (dec_false fact1209) (dec_false
    fact1210) (dec_false fact1211) (dec_false fact1212) (dec_false fact1204) (dec_false fact1214)
    (dec_false fact1215) (dec_true fact1216) (dec_false fact1206) (dec_false fact1213)

/-- Existence of the indicated topological profile. -/
theorem existsRow789 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808703 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.DeletedPlank), inferInstance, realises789⟩
-- 111111110010000010010000000100: bridge-tree-plank-ordinal

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness790 : (T0Space TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (T1Space
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (T2Space
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (T25Space
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (NormalSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (¬(CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BridgeProfiles.PlankOrdinal)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(DiscreteTopology TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.BridgeProfiles.PlankOrdinal))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.BridgeProfiles.PlankOrdinal) ∧
    (¬(CompactSpace TopologyByExample.BridgeProfiles.PlankOrdinal)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.PlankOrdinal)) := ⟨fact1219, fact1221, fact1220, fact1226,
    fact1225, fact1227, fact1224, fact1222, fact1218, fact1228, fact1229, fact1234, fact1235,
    fact1236, fact1237, fact1241, fact1217, fact1231, fact1243, fact1230, fact1244, fact1245,
    fact1247, fact1248, fact1240, fact1239, fact1249, fact1250, fact1251, fact1238⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises790 : Core.studyRow (TopologyByExample.BridgeProfiles.PlankOrdinal) = (fun i ↦
    (134808831 : Nat).testBit i.val) :=
  Core.mk_realises 134808831 (dec_true fact1219) (dec_true fact1221) (dec_true fact1220) (dec_true
    fact1226) (dec_true fact1225) (dec_true fact1227) (dec_true fact1224) (dec_true fact1222)
    (dec_false fact1218) (dec_false fact1228) (dec_true fact1229) (dec_false fact1234) (dec_false
    fact1235) (dec_false fact1236) (dec_false fact1237) (dec_false fact1241) (dec_true fact1217)
    (dec_false fact1231) (dec_false fact1243) (dec_true fact1230) (dec_false fact1244) (dec_false
    fact1245) (dec_false fact1247) (dec_false fact1248) (dec_false fact1240) (dec_false fact1239)
    (dec_false fact1249) (dec_true fact1250) (dec_false fact1251) (dec_false fact1238)

/-- Existence of the indicated topological profile. -/
theorem existsRow790 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134808831 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.PlankOrdinal), inferInstance, realises790⟩
-- 111111111010000010010000000100: bridge-tree-ordinal

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness791 : (T0Space TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (T1Space
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (T2Space
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (T25Space
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (NormalSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BridgeProfiles.OrdinalSeed) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(DiscreteTopology TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.BridgeProfiles.OrdinalSeed))
    ∧ (TopologyByExample.CountablyMetacompactSpace TopologyByExample.BridgeProfiles.OrdinalSeed) ∧
    (¬(CompactSpace TopologyByExample.BridgeProfiles.OrdinalSeed)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.OrdinalSeed)) := ⟨fact1254, fact1253, fact1252, fact1260,
    fact1259, fact1261, fact1258, fact1256, fact1255, fact1262, fact1264, fact1269, fact1270,
    fact1271, fact1272, fact1275, fact1263, fact1266, fact1277, fact1265, fact1278, fact1279,
    fact1281, fact1282, fact1274, fact1273, fact1283, fact1284, fact1286, fact1285⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises791 : Core.studyRow (TopologyByExample.BridgeProfiles.OrdinalSeed) = (fun i ↦
    (134809087 : Nat).testBit i.val) :=
  Core.mk_realises 134809087 (dec_true fact1254) (dec_true fact1253) (dec_true fact1252) (dec_true
    fact1260) (dec_true fact1259) (dec_true fact1261) (dec_true fact1258) (dec_true fact1256)
    (dec_true fact1255) (dec_false fact1262) (dec_true fact1264) (dec_false fact1269) (dec_false
    fact1270) (dec_false fact1271) (dec_false fact1272) (dec_false fact1275) (dec_true fact1263)
    (dec_false fact1266) (dec_false fact1277) (dec_true fact1265) (dec_false fact1278) (dec_false
    fact1279) (dec_false fact1281) (dec_false fact1282) (dec_false fact1274) (dec_false fact1273)
    (dec_false fact1283) (dec_true fact1284) (dec_false fact1286) (dec_false fact1285)

/-- Existence of the indicated topological profile. -/
theorem existsRow791 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134809087 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.OrdinalSeed), inferInstance, realises791⟩
-- 111111111110000010010000000100: bridge-tree-bing-h

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness792 : (T0Space TopologyByExample.BridgeProfiles.BingH) ∧ (T1Space
    TopologyByExample.BridgeProfiles.BingH) ∧ (T2Space TopologyByExample.BridgeProfiles.BingH) ∧
    (T25Space TopologyByExample.BridgeProfiles.BingH) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.BridgeProfiles.BingH) ∧
    (RegularSpace TopologyByExample.BridgeProfiles.BingH) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (NormalSpace TopologyByExample.BridgeProfiles.BingH)
    ∧ (CompletelyNormalSpace TopologyByExample.BridgeProfiles.BingH) ∧ (PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.BingH) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.BingH)) ∧ (¬(ParacompactSpace
    TopologyByExample.BridgeProfiles.BingH)) := ⟨fact1289, fact1288, fact1287, fact1296, fact1295,
    fact1297, fact1294, fact1292, fact1291, fact1290, fact1299, fact1304, fact1305, fact1306,
    fact1309, fact1310, fact1298, fact1301, fact1312, fact1300, fact1313, fact1314, fact1318,
    fact1319, fact1308, fact1307, fact1320, fact1321, fact1316, fact1315⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises792 : Core.studyRow (TopologyByExample.BridgeProfiles.BingH) = (fun i ↦ (134809599
    : Nat).testBit i.val) :=
  Core.mk_realises 134809599 (dec_true fact1289) (dec_true fact1288) (dec_true fact1287) (dec_true
    fact1296) (dec_true fact1295) (dec_true fact1297) (dec_true fact1294) (dec_true fact1292)
    (dec_true fact1291) (dec_true fact1290) (dec_true fact1299) (dec_false fact1304) (dec_false
    fact1305) (dec_false fact1306) (dec_false fact1309) (dec_false fact1310) (dec_true fact1298)
    (dec_false fact1301) (dec_false fact1312) (dec_true fact1300) (dec_false fact1313) (dec_false
    fact1314) (dec_false fact1318) (dec_false fact1319) (dec_false fact1308) (dec_false fact1307)
    (dec_false fact1320) (dec_true fact1321) (dec_false fact1316) (dec_false fact1315)

/-- Existence of the indicated topological profile. -/
theorem existsRow792 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (134809599 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.BingH), inferInstance, realises792⟩
-- 000001110000000000000010000100: product(cantor-set, sum(indiscrete-pair, omega-one))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness837 : (¬(T0Space ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(T1Space ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(T2Space ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(T25Space ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool)
    × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (RegularSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (CompletelyRegularSpace ((ℕ → Bool)
    × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (NormalSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(CompletelyNormalSpace ((ℕ → Bool)
    × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(PerfectlyNormalSpace ((ℕ →
    Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(PreconnectedSpace ((ℕ →
    Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(LocallyConnectedSpace ((ℕ →
    Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(LocallyPathConnectedSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ →
    Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(TotallyDisconnectedSpace
    ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(TotallySeparatedSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (ZeroDimensionalSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(DiscreteTopology ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne)))) ∧ (¬(CompactSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) ∧ (¬(ParacompactSpace ((ℕ → Bool) ×
    ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))))) := ⟨fact1323, fact1324, fact1325,
    fact1326, fact1327, fact1328, fact1329, fact1331, fact1332, fact1333, fact1334, fact1335,
    fact1336, fact1337, fact1338, fact1339, fact1343, fact1344, fact1345, fact1346, fact1347,
    fact1348, fact1349, fact1350, fact1351, fact1352, fact1353, fact1354, fact1355, fact1356⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises837 : Core.studyRow ((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕
    (TopologyByExample.OmegaOne))) = (fun i ↦ (138412256 : Nat).testBit i.val) :=
  Core.mk_realises 138412256 (dec_false fact1323) (dec_false fact1324) (dec_false fact1325)
    (dec_false fact1326) (dec_false fact1327) (dec_true fact1328) (dec_true fact1329) (dec_true
    fact1331) (dec_false fact1332) (dec_false fact1333) (dec_false fact1334) (dec_false fact1335)
    (dec_false fact1336) (dec_false fact1337) (dec_false fact1338) (dec_false fact1339) (dec_false
    fact1343) (dec_false fact1344) (dec_false fact1345) (dec_false fact1346) (dec_false fact1347)
    (dec_false fact1348) (dec_true fact1349) (dec_false fact1350) (dec_false fact1351) (dec_false
    fact1352) (dec_false fact1353) (dec_true fact1354) (dec_false fact1355) (dec_false fact1356)

/-- Existence of the indicated topological profile. -/
theorem existsRow837 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (138412256 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) × ((WithTopology Bool ⊤) ⊕ (TopologyByExample.OmegaOne))), inferInstance,
    realises837⟩
-- 111111110000000000011110000100: product(cantor-set, omega-one)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness841 : (T0Space ((ℕ → Bool) × (TopologyByExample.OmegaOne))) ∧ (T1Space ((ℕ → Bool)
    × (TopologyByExample.OmegaOne))) ∧ (T2Space ((ℕ → Bool) × (TopologyByExample.OmegaOne))) ∧
    (T25Space ((ℕ → Bool) × (TopologyByExample.OmegaOne))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) ∧
    (RegularSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))) ∧ (CompletelyRegularSpace ((ℕ →
    Bool) × (TopologyByExample.OmegaOne))) ∧ (NormalSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (¬(CompletelyNormalSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(PerfectlyNormalSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(PreconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (TotallyDisconnectedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (TotallySeparatedSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (ZeroDimensionalSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(DiscreteTopology ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ×
    (TopologyByExample.OmegaOne))) ∧ (¬(CompactSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne))))
    ∧ (¬(ParacompactSpace ((ℕ → Bool) × (TopologyByExample.OmegaOne)))) := ⟨Shared01.fact862,
    Shared01.fact863, Shared01.fact865, Shared01.fact877, Shared01.fact850, Shared01.fact858,
    Shared01.fact840, Shared01.fact855, Shared01.fact836, Shared01.fact857, fact1358, fact1359,
    fact1360, fact1361, fact1362, fact1363, fact1364, fact1365, fact1366, Shared01.fact872,
    Shared01.fact869, Shared01.fact874, fact1367, fact1368, fact1369, Shared01.fact851,
    Shared01.fact824, Shared01.fact844, fact1370, Shared01.fact856⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises841 : Core.studyRow ((ℕ → Bool) × (TopologyByExample.OmegaOne)) = (fun i ↦
    (142082303 : Nat).testBit i.val) :=
  Core.mk_realises 142082303 (dec_true Shared01.fact862) (dec_true Shared01.fact863) (dec_true
    Shared01.fact865) (dec_true Shared01.fact877) (dec_true Shared01.fact850) (dec_true
    Shared01.fact858) (dec_true Shared01.fact840) (dec_true Shared01.fact855) (dec_false
    Shared01.fact836) (dec_false Shared01.fact857) (dec_false fact1358) (dec_false fact1359)
    (dec_false fact1360) (dec_false fact1361) (dec_false fact1362) (dec_false fact1363) (dec_false
    fact1364) (dec_false fact1365) (dec_false fact1366) (dec_true Shared01.fact872) (dec_true
    Shared01.fact869) (dec_true Shared01.fact874) (dec_true fact1367) (dec_false fact1368)
    (dec_false fact1369) (dec_false Shared01.fact851) (dec_false Shared01.fact824) (dec_true
    Shared01.fact844) (dec_false fact1370) (dec_false Shared01.fact856)

/-- Existence of the indicated topological profile. -/
theorem existsRow841 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (142082303 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) × (TopologyByExample.OmegaOne)), inferInstance, realises841⟩
-- 111111111100000000000000000101: sum(butterfly-space, rationals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness894 : (T0Space ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (T1Space
    ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (T2Space ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧
    (T25Space ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧
    (RegularSpace ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (CompletelyRegularSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (NormalSpace ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧
    (CompletelyNormalSpace ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (PerfectlyNormalSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Butterfly) ⊕
    (ℚ)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧
    (¬(LocallyConnectedSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Butterfly) ⊕
    (ℚ)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.Butterfly) ⊕ (ℚ))) ∧
    (¬(CompactSpace ((TopologyByExample.Butterfly) ⊕ (ℚ)))) ∧ (ParacompactSpace
    ((TopologyByExample.Butterfly) ⊕ (ℚ))) := ⟨fact1371, fact1372, fact1373, fact1374, fact1375,
    fact1376, fact1377, fact1378, fact1379, fact1380, fact1381, fact1382, fact1383, fact1384,
    fact1385, fact1386, fact1387, fact1389, fact1390, fact1388, fact1391, fact1392, fact1393,
    fact1394, fact1395, fact1396, fact1397, fact1398, fact1399, fact1400⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises894 : Core.studyRow ((TopologyByExample.Butterfly) ⊕ (ℚ)) = (fun i ↦ (671089663 :
    Nat).testBit i.val) :=
  Core.mk_realises 671089663 (dec_true fact1371) (dec_true fact1372) (dec_true fact1373) (dec_true
    fact1374) (dec_true fact1375) (dec_true fact1376) (dec_true fact1377) (dec_true fact1378)
    (dec_true fact1379) (dec_true fact1380) (dec_false fact1381) (dec_false fact1382) (dec_false
    fact1383) (dec_false fact1384) (dec_false fact1385) (dec_false fact1386) (dec_false fact1387)
    (dec_false fact1389) (dec_false fact1390) (dec_false fact1388) (dec_false fact1391) (dec_false
    fact1392) (dec_false fact1393) (dec_false fact1394) (dec_false fact1395) (dec_false fact1396)
    (dec_false fact1397) (dec_true fact1398) (dec_false fact1399) (dec_true fact1400)

/-- Existence of the indicated topological profile. -/
theorem existsRow894 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671089663 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Butterfly) ⊕ (ℚ)), inferInstance, realises894⟩
-- 111111111110000000000000000101: wedge(butterfly-space, knaster-kuratowski-fan)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness907 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan))) ∧ (T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan))) := ⟨fact1401, fact1402, fact1403, fact1404,
    fact1405, fact1406, fact1407, fact1408, fact1409, fact1410, fact1411, fact1412, fact1413,
    fact1414, fact1415, fact1416, fact1418, fact1419, fact1420, fact1417, fact1421, fact1422,
    fact1423, fact1424, fact1425, fact1426, fact1427, fact1428, fact1429, fact1430⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises907 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.KnasterKuratowskiFan)) = (fun i ↦ (671090687 :
    Nat).testBit i.val) :=
  Core.mk_realises 671090687 (dec_true fact1401) (dec_true fact1402) (dec_true fact1403) (dec_true
    fact1404) (dec_true fact1405) (dec_true fact1406) (dec_true fact1407) (dec_true fact1408)
    (dec_true fact1409) (dec_true fact1410) (dec_true fact1411) (dec_false fact1412) (dec_false
    fact1413) (dec_false fact1414) (dec_false fact1415) (dec_false fact1416) (dec_false fact1418)
    (dec_false fact1419) (dec_false fact1420) (dec_false fact1417) (dec_false fact1421) (dec_false
    fact1422) (dec_false fact1423) (dec_false fact1424) (dec_false fact1425) (dec_false fact1426)
    (dec_false fact1427) (dec_true fact1428) (dec_false fact1429) (dec_true fact1430)

/-- Existence of the indicated topological profile. -/
theorem existsRow907 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671090687 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.KnasterKuratowskiFan)), inferInstance, realises907⟩
-- 000001111011000000000000000101: wedge( wedge( indiscrete-tail-blowup( long-circle),
--   indiscrete-tail-blowup( warsaw-circle)), butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness916 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly))) ∧ (CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly))) := ⟨fact1431, fact1432, fact1433, fact1434, fact1435, fact1436,
    fact1437, fact1438, fact1439, fact1441, fact1442, fact1443, fact1444, fact1445, fact1446,
    fact1447, fact1449, fact1451, fact1448, fact1452, fact1453, fact1454, fact1455, fact1456,
    fact1457, fact1458, fact1459, fact1461, fact1462, fact1464⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises916 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp (OnePoint
    TopologyByExample.OpenLongRay)) (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.WarsawCircle))) (TopologyByExample.Butterfly)) = (fun i ↦ (671092192 :
    Nat).testBit i.val) :=
  Core.mk_realises 671092192 (dec_false fact1431) (dec_false fact1432) (dec_false fact1433)
    (dec_false fact1434) (dec_false fact1435) (dec_true fact1436) (dec_true fact1437) (dec_true
    fact1438) (dec_true fact1439) (dec_false fact1441) (dec_true fact1442) (dec_true fact1443)
    (dec_false fact1444) (dec_false fact1445) (dec_false fact1446) (dec_false fact1447) (dec_false
    fact1449) (dec_false fact1451) (dec_false fact1448) (dec_false fact1452) (dec_false fact1453)
    (dec_false fact1454) (dec_false fact1455) (dec_false fact1456) (dec_false fact1457) (dec_false
    fact1458) (dec_false fact1459) (dec_true fact1461) (dec_false fact1462) (dec_true fact1464)

/-- Existence of the indicated topological profile. -/
theorem existsRow916 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671092192 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (OnePoint TopologyByExample.OpenLongRay))
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.WarsawCircle)))
    (TopologyByExample.Butterfly)), inferInstance, realises916⟩
-- 000000011011100000000000000101: wedge( open-extension( product( warsaw-circle,
--   indiscrete-reals)), butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness925 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (¬(LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly))) := ⟨fact1469, fact1472, fact1474, fact1476, fact1478, fact1479,
    fact1480, fact1481, fact1482, fact1483, fact1484, fact1485, fact1486, fact1487, fact1488,
    fact1491, fact1493, fact1495, fact1492, fact1496, fact1497, fact1498, fact1499, fact1500,
    fact1501, fact1502, fact1503, fact1506, fact1507, fact1509⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises925 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)) = (fun i ↦ (671096192 : Nat).testBit i.val) :=
  Core.mk_realises 671096192 (dec_false fact1469) (dec_false fact1472) (dec_false fact1474)
    (dec_false fact1476) (dec_false fact1478) (dec_false fact1479) (dec_false fact1480) (dec_true
    fact1481) (dec_true fact1482) (dec_false fact1483) (dec_true fact1484) (dec_true fact1485)
    (dec_true fact1486) (dec_false fact1487) (dec_false fact1488) (dec_false fact1491) (dec_false
    fact1493) (dec_false fact1495) (dec_false fact1492) (dec_false fact1496) (dec_false fact1497)
    (dec_false fact1498) (dec_false fact1499) (dec_false fact1500) (dec_false fact1501) (dec_false
    fact1502) (dec_false fact1503) (dec_true fact1506) (dec_false fact1507) (dec_true fact1509)

/-- Existence of the indicated topological profile. -/
theorem existsRow925 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671096192 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((TopologyByExample.WarsawCircle) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)),
    inferInstance, realises925⟩
-- 111111111100010000000000000101: sum(bernstein-connected-set, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness943 : (T0Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (T1Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (T2Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (T25Space ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))) ∧ (RegularSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))) ∧
    (CompletelyRegularSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (NormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))) ∧
    (PerfectlyNormalSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(PreconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (LocallyConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(LocallyPathConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TotallySeparatedSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))) := ⟨fact1510,
    fact1511, fact1512, fact1513, fact1514, fact1515, fact1516, fact1517, fact1518, fact1519,
    fact1521, fact1522, fact1523, fact1524, fact1525, fact1526, fact1527, fact1529, fact1530,
    fact1528, fact1531, fact1532, fact1533, fact1534, fact1535, fact1536, fact1537, fact1538,
    fact1539, fact1540⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises943 : Core.studyRow ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)) = (fun i ↦ (671097855 : Nat).testBit i.val) :=
  Core.mk_realises 671097855 (dec_true fact1510) (dec_true fact1511) (dec_true fact1512) (dec_true
    fact1513) (dec_true fact1514) (dec_true fact1515) (dec_true fact1516) (dec_true fact1517)
    (dec_true fact1518) (dec_true fact1519) (dec_false fact1521) (dec_false fact1522) (dec_false
    fact1523) (dec_true fact1524) (dec_false fact1525) (dec_false fact1526) (dec_false fact1527)
    (dec_false fact1529) (dec_false fact1530) (dec_false fact1528) (dec_false fact1531) (dec_false
    fact1532) (dec_false fact1533) (dec_false fact1534) (dec_false fact1535) (dec_false fact1536)
    (dec_false fact1537) (dec_true fact1538) (dec_false fact1539) (dec_true fact1540)

/-- Existence of the indicated topological profile. -/
theorem existsRow943 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097855 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)), inferInstance,
    realises943⟩
-- 100000000010010000000000000101: wedge(closed-long-ray, khalimsky-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness945 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine))) := ⟨fact1541,
    fact1542, fact1543, fact1544, fact1545, fact1546, fact1547, fact1548, fact1549, fact1550,
    fact1551, fact1552, fact1553, fact1554, fact1555, fact1556, fact1557, fact1558, fact1559,
    fact1560, fact1561, fact1562, fact1563, fact1564, fact1565, fact1566, fact1567, fact1568,
    fact1569, fact1570⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises945 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.KhalimskyLine)) = (fun i ↦ (671097857 :
    Nat).testBit i.val) :=
  Core.mk_realises 671097857 (dec_true fact1541) (dec_false fact1542) (dec_false fact1543)
    (dec_false fact1544) (dec_false fact1545) (dec_false fact1546) (dec_false fact1547) (dec_false
    fact1548) (dec_false fact1549) (dec_false fact1550) (dec_true fact1551) (dec_false fact1552)
    (dec_false fact1553) (dec_true fact1554) (dec_false fact1555) (dec_false fact1556) (dec_false
    fact1557) (dec_false fact1558) (dec_false fact1559) (dec_false fact1560) (dec_false fact1561)
    (dec_false fact1562) (dec_false fact1563) (dec_false fact1564) (dec_false fact1565) (dec_false
    fact1566) (dec_false fact1567) (dec_true fact1568) (dec_false fact1569) (dec_true fact1570)

/-- Existence of the indicated topological profile. -/
theorem existsRow945 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671097857 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.KhalimskyLine)), inferInstance, realises945⟩
-- 000001110010010000000000000101: indiscrete-loop-blowup(product(closed-long-ray, real-line))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness949 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) ×
    (ℝ))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) ×
    (ℝ)))) ∧ (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ)))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ)))) ∧ (¬(CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((OnePoint TopologyByExample.LongRay) × (ℝ))))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ)))) :=
    ⟨fact1572, fact1573, fact1574, fact1575, fact1576, fact1578, fact1580, fact1584, fact1586,
    fact1588, fact1590, fact1593, fact1595, fact1597, fact1599, fact1600, fact1601, fact1602,
    fact1603, fact1604, fact1605, fact1606, fact1607, fact1608, fact1609, fact1610, fact1611,
    fact1613, fact1615, fact1616⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises949 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp ((OnePoint
    TopologyByExample.LongRay) × (ℝ))) = (fun i ↦ (671098080 : Nat).testBit i.val) :=
  Core.mk_realises 671098080 (dec_false fact1572) (dec_false fact1573) (dec_false fact1574)
    (dec_false fact1575) (dec_false fact1576) (dec_true fact1578) (dec_true fact1580) (dec_true
    fact1584) (dec_false fact1586) (dec_false fact1588) (dec_true fact1590) (dec_false fact1593)
    (dec_false fact1595) (dec_true fact1597) (dec_false fact1599) (dec_false fact1600) (dec_false
    fact1601) (dec_false fact1602) (dec_false fact1603) (dec_false fact1604) (dec_false fact1605)
    (dec_false fact1606) (dec_false fact1607) (dec_false fact1608) (dec_false fact1609) (dec_false
    fact1610) (dec_false fact1611) (dec_true fact1613) (dec_false fact1615) (dec_true fact1616)

/-- Existence of the indicated topological profile. -/
theorem existsRow949 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098080 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((OnePoint TopologyByExample.LongRay) × (ℝ))),
    inferInstance, realises949⟩
-- 111111110010010000000000000101: product(closed-long-ray, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness950 : (T0Space ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧ (T1Space ((OnePoint
    TopologyByExample.LongRay) × (ℝ))) ∧ (T2Space ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧
    (T25Space ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧
    (RegularSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧ (NormalSpace ((OnePoint
    TopologyByExample.LongRay) × (ℝ))) ∧ (¬(CompletelyNormalSpace ((OnePoint
    TopologyByExample.LongRay) × (ℝ)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.LongRay) × (ℝ)))) ∧ (PreconnectedSpace ((OnePoint TopologyByExample.LongRay)
    × (ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))))
    ∧ (LocallyConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (ℝ)))) ∧ (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TotallySeparatedSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(ZeroDimensionalSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(DiscreteTopology ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))))
    ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint TopologyByExample.LongRay) × (ℝ))) ∧
    (¬(CompactSpace ((OnePoint TopologyByExample.LongRay) × (ℝ)))) ∧ (ParacompactSpace ((OnePoint
    TopologyByExample.LongRay) × (ℝ))) := ⟨fact1617, fact1618, fact1582, fact1619, fact1620,
    fact1577, fact1579, fact1583, fact1585, fact1587, fact1589, fact1592, fact1594, fact1596,
    fact1598, fact1621, fact1622, fact1623, fact1624, fact1625, fact1626, fact1627, fact1628,
    fact1629, fact1630, fact1631, fact1632, fact1612, fact1614, fact1581⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises950 : Core.studyRow ((OnePoint TopologyByExample.LongRay) × (ℝ)) = (fun i ↦
    (671098111 : Nat).testBit i.val) :=
  Core.mk_realises 671098111 (dec_true fact1617) (dec_true fact1618) (dec_true fact1582) (dec_true
    fact1619) (dec_true fact1620) (dec_true fact1577) (dec_true fact1579) (dec_true fact1583)
    (dec_false fact1585) (dec_false fact1587) (dec_true fact1589) (dec_false fact1592) (dec_false
    fact1594) (dec_true fact1596) (dec_false fact1598) (dec_false fact1621) (dec_false fact1622)
    (dec_false fact1623) (dec_false fact1624) (dec_false fact1625) (dec_false fact1626) (dec_false
    fact1627) (dec_false fact1628) (dec_false fact1629) (dec_false fact1630) (dec_false fact1631)
    (dec_false fact1632) (dec_true fact1612) (dec_false fact1614) (dec_true fact1581)

/-- Existence of the indicated topological profile. -/
theorem existsRow950 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098111 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.LongRay) × (ℝ)), inferInstance, realises950⟩
-- 000001111010010000000000000101: wedge(real-line, indiscrete-loop-blowup(closed-long-ray))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness953 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) := ⟨fact1633, fact1634, fact1635, fact1636, fact1637, fact1638,
    fact1639, fact1640, fact1641, fact1643, fact1644, fact1645, fact1646, fact1648, fact1649,
    fact1650, fact1653, fact1654, fact1652, fact1656, fact1658, fact1660, fact1662, fact1664,
    fact1666, fact1668, fact1670, fact1672, fact1673, fact1675⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises953 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℝ)
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) = (fun i ↦
    (671098336 : Nat).testBit i.val) :=
  Core.mk_realises 671098336 (dec_false fact1633) (dec_false fact1634) (dec_false fact1635)
    (dec_false fact1636) (dec_false fact1637) (dec_true fact1638) (dec_true fact1639) (dec_true
    fact1640) (dec_true fact1641) (dec_false fact1643) (dec_true fact1644) (dec_false fact1645)
    (dec_false fact1646) (dec_true fact1648) (dec_false fact1649) (dec_false fact1650) (dec_false
    fact1653) (dec_false fact1654) (dec_false fact1652) (dec_false fact1656) (dec_false fact1658)
    (dec_false fact1660) (dec_false fact1662) (dec_false fact1664) (dec_false fact1666) (dec_false
    fact1668) (dec_false fact1670) (dec_true fact1672) (dec_false fact1673) (dec_true fact1675)

/-- Existence of the indicated topological profile. -/
theorem existsRow953 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098336 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℝ) (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))), inferInstance, realises953⟩
-- 111111111010010000000000000101: wedge(closed-long-ray, real-line)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness954 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (ℝ))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (PreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (ℝ))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (ℝ))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (ℝ)))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (ℝ)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ))) := ⟨fact1676,
    fact1677, fact1678, fact1679, fact1680, fact1681, fact1682, fact1683, fact1684, fact1685,
    fact1686, fact1687, fact1688, fact1689, fact1690, fact1691, fact1692, fact1693, fact1694,
    fact1695, fact1696, fact1697, fact1698, fact1699, fact1700, fact1701, fact1702, fact1703,
    fact1704, fact1705⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises954 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (ℝ)) = (fun i ↦ (671098367 : Nat).testBit i.val) :=
  Core.mk_realises 671098367 (dec_true fact1676) (dec_true fact1677) (dec_true fact1678) (dec_true
    fact1679) (dec_true fact1680) (dec_true fact1681) (dec_true fact1682) (dec_true fact1683)
    (dec_true fact1684) (dec_false fact1685) (dec_true fact1686) (dec_false fact1687) (dec_false
    fact1688) (dec_true fact1689) (dec_false fact1690) (dec_false fact1691) (dec_false fact1692)
    (dec_false fact1693) (dec_false fact1694) (dec_false fact1695) (dec_false fact1696) (dec_false
    fact1697) (dec_false fact1698) (dec_false fact1699) (dec_false fact1700) (dec_false fact1701)
    (dec_false fact1702) (dec_true fact1703) (dec_false fact1704) (dec_true fact1705)

/-- Existence of the indicated topological profile. -/
theorem existsRow954 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098367 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay) (ℝ)), inferInstance,
    realises954⟩
-- 111111111110010000000000000101: wedge(bernstein-connected-set, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness956 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly))) ∧ (T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧
    (PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly))) := ⟨fact1706,
    fact1707, fact1708, fact1709, fact1710, fact1711, fact1712, fact1713, fact1714, fact1715,
    fact1716, fact1717, fact1718, fact1719, fact1720, fact1721, fact1723, fact1724, fact1725,
    fact1722, fact1726, fact1727, fact1728, fact1729, fact1730, fact1731, fact1732, fact1733,
    fact1734, fact1735⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises956 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.BernsteinPlane.carrier) (TopologyByExample.Butterfly)) = (fun i ↦ (671098879
    : Nat).testBit i.val) :=
  Core.mk_realises 671098879 (dec_true fact1706) (dec_true fact1707) (dec_true fact1708) (dec_true
    fact1709) (dec_true fact1710) (dec_true fact1711) (dec_true fact1712) (dec_true fact1713)
    (dec_true fact1714) (dec_true fact1715) (dec_true fact1716) (dec_false fact1717) (dec_false
    fact1718) (dec_true fact1719) (dec_false fact1720) (dec_false fact1721) (dec_false fact1723)
    (dec_false fact1724) (dec_false fact1725) (dec_false fact1722) (dec_false fact1726) (dec_false
    fact1727) (dec_false fact1728) (dec_false fact1729) (dec_false fact1730) (dec_false fact1731)
    (dec_false fact1732) (dec_true fact1733) (dec_false fact1734) (dec_true fact1735)

/-- Existence of the indicated topological profile. -/
theorem existsRow956 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671098879 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.BernsteinPlane.carrier)
    (TopologyByExample.Butterfly)), inferInstance, realises956⟩
-- 000000011011010000000000000101: wedge( indiscrete-tail-blowup( open-extension( product(
--   long-circle, indiscrete-reals))), butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness963 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(T1Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(T25Space (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (NormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly))) := ⟨fact1739, fact1741, fact1749, fact1751, fact1753,
    fact1754, fact1757, fact1760, fact1764, fact1767, fact1770, fact1773, fact1775, fact1779,
    fact1783, fact1785, fact1787, fact1788, fact1786, fact1789, fact1790, fact1791, fact1792,
    fact1793, fact1794, fact1795, fact1796, fact1800, fact1801, fact1804⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises963 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.IndiscreteTailBlowUp (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))) (TopologyByExample.Butterfly)) = (fun
    i ↦ (671100288 : Nat).testBit i.val) :=
  Core.mk_realises 671100288 (dec_false fact1739) (dec_false fact1741) (dec_false fact1749)
    (dec_false fact1751) (dec_false fact1753) (dec_false fact1754) (dec_false fact1757) (dec_true
    fact1760) (dec_true fact1764) (dec_false fact1767) (dec_true fact1770) (dec_true fact1773)
    (dec_false fact1775) (dec_true fact1779) (dec_false fact1783) (dec_false fact1785) (dec_false
    fact1787) (dec_false fact1788) (dec_false fact1786) (dec_false fact1789) (dec_false fact1790)
    (dec_false fact1791) (dec_false fact1792) (dec_false fact1793) (dec_false fact1794) (dec_false
    fact1795) (dec_false fact1796) (dec_true fact1800) (dec_false fact1801) (dec_true fact1804)

/-- Existence of the indicated topological profile. -/
theorem existsRow963 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671100288 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.IndiscreteTailBlowUp
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤)))) (TopologyByExample.Butterfly)), inferInstance, realises963⟩
-- 000000011011110000000000000101: wedge( open-extension( product( long-circle, indiscrete-reals)),
--   butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness974 : (¬(T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly))) ∧
    (¬(CompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension
    ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤)))
    (TopologyByExample.Butterfly))) := ⟨fact1807, fact1809, fact1811, fact1813, fact1815, fact1816,
    fact1817, fact1818, fact1819, fact1820, fact1821, fact1822, fact1826, fact1827, fact1828,
    fact1831, fact1833, fact1834, fact1832, fact1835, fact1836, fact1837, fact1838, fact1839,
    fact1840, fact1841, fact1842, fact1843, fact1844, fact1845⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises974 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.OpenExtension ((OnePoint TopologyByExample.OpenLongRay) × (WithTopology (ℝ)
    ⊤))) (TopologyByExample.Butterfly)) = (fun i ↦ (671104384 : Nat).testBit i.val) :=
  Core.mk_realises 671104384 (dec_false fact1807) (dec_false fact1809) (dec_false fact1811)
    (dec_false fact1813) (dec_false fact1815) (dec_false fact1816) (dec_false fact1817) (dec_true
    fact1818) (dec_true fact1819) (dec_false fact1820) (dec_true fact1821) (dec_true fact1822)
    (dec_true fact1826) (dec_true fact1827) (dec_false fact1828) (dec_false fact1831) (dec_false
    fact1833) (dec_false fact1834) (dec_false fact1832) (dec_false fact1835) (dec_false fact1836)
    (dec_false fact1837) (dec_false fact1838) (dec_false fact1839) (dec_false fact1840) (dec_false
    fact1841) (dec_false fact1842) (dec_true fact1843) (dec_false fact1844) (dec_true fact1845)

/-- Existence of the indicated topological profile. -/
theorem existsRow974 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671104384 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.OpenExtension ((OnePoint
    TopologyByExample.OpenLongRay) × (WithTopology (ℝ) ⊤))) (TopologyByExample.Butterfly)),
    inferInstance, realises974⟩
-- 111111111111110000000000000101: uniform-cone(sum(bernstein-connected-set, butterfly-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness979 : (T0Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧ (T1Space
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (T2Space (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧ (T25Space
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (RegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (CompletelyRegularSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧ (NormalSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (CompletelyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (PerfectlyNormalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (PreconnectedSpace (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (LocallyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (¬(DiscreteTopology (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier)
    ⊕ (TopologyByExample.Butterfly))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(CompactSpace (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))))) ∧
    (ParacompactSpace (TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly)))) := ⟨fact1846, fact1847, fact1848, fact1849, fact1850,
    fact1851, fact1852, fact1854, fact1856, fact1855, fact1858, fact1857, fact1859, fact1860,
    fact1861, fact1862, fact1864, fact1865, fact1866, fact1868, fact1871, fact1872, fact1873,
    fact1874, fact1870, fact1869, fact1875, fact1876, fact1877, fact1878⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises979 : Core.studyRow (TopologyByExample.UniformCone
    ((TopologyByExample.BernsteinPlane.carrier) ⊕ (TopologyByExample.Butterfly))) = (fun i ↦
    (671105023 : Nat).testBit i.val) :=
  Core.mk_realises 671105023 (dec_true fact1846) (dec_true fact1847) (dec_true fact1848) (dec_true
    fact1849) (dec_true fact1850) (dec_true fact1851) (dec_true fact1852) (dec_true fact1854)
    (dec_true fact1856) (dec_true fact1855) (dec_true fact1858) (dec_true fact1857) (dec_true
    fact1859) (dec_true fact1860) (dec_false fact1861) (dec_false fact1862) (dec_false fact1864)
    (dec_false fact1865) (dec_false fact1866) (dec_false fact1868) (dec_false fact1871) (dec_false
    fact1872) (dec_false fact1873) (dec_false fact1874) (dec_false fact1870) (dec_false fact1869)
    (dec_false fact1875) (dec_true fact1876) (dec_false fact1877) (dec_true fact1878)

/-- Existence of the indicated topological profile. -/
theorem existsRow979 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671105023 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.UniformCone ((TopologyByExample.BernsteinPlane.carrier) ⊕
    (TopologyByExample.Butterfly))), inferInstance, realises979⟩
-- 111111111100011100000000000101: sum(butterfly-space, butterfly-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1022 : (T0Space ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧
    (T1Space ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧ (T2Space
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧ (T25Space
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (RegularSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (CompletelyRegularSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (NormalSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (CompletelyNormalSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (PerfectlyNormalSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (¬(PreconnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (LocallyConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(TotallyDisconnectedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(TotallySeparatedSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧ (¬(ZeroDimensionalSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(DiscreteTopology ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) ∧ (¬(CompactSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)))) ∧ (ParacompactSpace
    ((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly))) := ⟨fact1879, fact1880,
    fact1881, fact1882, fact1883, fact1884, fact1885, fact1886, fact1887, fact1888, fact1889,
    fact1890, fact1891, fact1892, fact1893, fact1894, fact1895, fact1897, fact1898, fact1896,
    fact1899, fact1900, fact1901, fact1902, fact1903, fact1904, fact1905, fact1906, fact1907,
    fact1908⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1022 : Core.studyRow ((TopologyByExample.Butterfly) ⊕
    (TopologyByExample.Butterfly)) = (fun i ↦ (671147007 : Nat).testBit i.val) :=
  Core.mk_realises 671147007 (dec_true fact1879) (dec_true fact1880) (dec_true fact1881) (dec_true
    fact1882) (dec_true fact1883) (dec_true fact1884) (dec_true fact1885) (dec_true fact1886)
    (dec_true fact1887) (dec_true fact1888) (dec_false fact1889) (dec_false fact1890) (dec_false
    fact1891) (dec_true fact1892) (dec_true fact1893) (dec_true fact1894) (dec_false fact1895)
    (dec_false fact1897) (dec_false fact1898) (dec_false fact1896) (dec_false fact1899) (dec_false
    fact1900) (dec_false fact1901) (dec_false fact1902) (dec_false fact1903) (dec_false fact1904)
    (dec_false fact1905) (dec_true fact1906) (dec_false fact1907) (dec_true fact1908)

/-- Existence of the indicated topological profile. -/
theorem existsRow1022 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671147007 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.Butterfly) ⊕ (TopologyByExample.Butterfly)), inferInstance, realises1022⟩
-- 100000011011111100000000000101: wedge(butterfly-space, open-extension(butterfly-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1034 : (T0Space (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))
    ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(CompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) := ⟨fact1909, fact1910,
    fact1911, fact1912, fact1913, fact1914, fact1915, fact1916, fact1917, fact1919, fact1920,
    fact1921, fact1922, fact1923, fact1924, fact1925, fact1927, fact1928, fact1926, fact1929,
    fact1930, fact1931, fact1932, fact1933, fact1934, fact1935, fact1936, fact1937, fact1938,
    fact1940⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1034 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.Butterfly) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))
    = (fun i ↦ (671153537 : Nat).testBit i.val) :=
  Core.mk_realises 671153537 (dec_true fact1909) (dec_false fact1910) (dec_false fact1911)
    (dec_false fact1912) (dec_false fact1913) (dec_false fact1914) (dec_false fact1915) (dec_true
    fact1916) (dec_true fact1917) (dec_false fact1919) (dec_true fact1920) (dec_true fact1921)
    (dec_true fact1922) (dec_true fact1923) (dec_true fact1924) (dec_true fact1925) (dec_false
    fact1927) (dec_false fact1928) (dec_false fact1926) (dec_false fact1929) (dec_false fact1930)
    (dec_false fact1931) (dec_false fact1932) (dec_false fact1933) (dec_false fact1934) (dec_false
    fact1935) (dec_false fact1936) (dec_true fact1937) (dec_false fact1938) (dec_true fact1940)

/-- Existence of the indicated topological profile. -/
theorem existsRow1034 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671153537 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.Butterfly)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))), inferInstance, realises1034⟩
-- 111111111111111100000000000101: butterfly-space

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1038 : (T0Space TopologyByExample.Butterfly) ∧ (T1Space
    TopologyByExample.Butterfly) ∧ (T2Space TopologyByExample.Butterfly) ∧ (T25Space
    TopologyByExample.Butterfly) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.Butterfly) ∧ (RegularSpace TopologyByExample.Butterfly) ∧
    (CompletelyRegularSpace TopologyByExample.Butterfly) ∧ (NormalSpace
    TopologyByExample.Butterfly) ∧ (CompletelyNormalSpace TopologyByExample.Butterfly) ∧
    (PerfectlyNormalSpace TopologyByExample.Butterfly) ∧ (PreconnectedSpace
    TopologyByExample.Butterfly) ∧ (TopologyByExample.PathPreconnectedSpace
    TopologyByExample.Butterfly) ∧ (TopologyByExample.ArcConnectedSpace
    TopologyByExample.Butterfly) ∧ (LocallyConnectedSpace TopologyByExample.Butterfly) ∧
    (LocallyPathConnectedSpace TopologyByExample.Butterfly) ∧
    (TopologyByExample.LocallyArcConnectedSpace TopologyByExample.Butterfly) ∧
    (¬(TopologyByExample.BiconnectedSpace TopologyByExample.Butterfly)) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.Butterfly)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.Butterfly)) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.Butterfly)) ∧
    (¬(TotallyDisconnectedSpace TopologyByExample.Butterfly)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.Butterfly)) ∧ (¬(ZeroDimensionalSpace TopologyByExample.Butterfly)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.Butterfly)) ∧ (¬(DiscreteTopology
    TopologyByExample.Butterfly)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.Butterfly)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.Butterfly)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.Butterfly) ∧ (¬(CompactSpace TopologyByExample.Butterfly)) ∧
    (ParacompactSpace TopologyByExample.Butterfly) := ⟨Shared03.fact38, Shared03.fact27,
    Shared03.fact26, Shared03.fact25, Shared03.fact24, Shared03.fact0, Shared03.fact19,
    Shared03.fact17, Shared03.fact14, Shared03.fact13, Shared03.fact20, Shared03.fact1,
    Shared03.fact3, Shared03.fact33, Shared03.fact32, Shared03.fact2, Shared03.fact6,
    Shared03.fact30, Shared03.fact37, Shared03.fact40, Shared03.fact39, Shared03.fact41,
    Shared03.fact42, Shared03.fact35, Shared03.fact5, Shared03.fact10, Shared03.fact11,
    Shared03.fact22, Shared03.fact7, Shared03.fact34⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1038 : Core.studyRow (TopologyByExample.Butterfly) = (fun i ↦ (671154175 :
    Nat).testBit i.val) :=
  Core.mk_realises 671154175 (dec_true Shared03.fact38) (dec_true Shared03.fact27) (dec_true
    Shared03.fact26) (dec_true Shared03.fact25) (dec_true Shared03.fact24) (dec_true
    Shared03.fact0) (dec_true Shared03.fact19) (dec_true Shared03.fact17) (dec_true
    Shared03.fact14) (dec_true Shared03.fact13) (dec_true Shared03.fact20) (dec_true
    Shared03.fact1) (dec_true Shared03.fact3) (dec_true Shared03.fact33) (dec_true Shared03.fact32)
    (dec_true Shared03.fact2) (dec_false Shared03.fact6) (dec_false Shared03.fact30) (dec_false
    Shared03.fact37) (dec_false Shared03.fact40) (dec_false Shared03.fact39) (dec_false
    Shared03.fact41) (dec_false Shared03.fact42) (dec_false Shared03.fact35) (dec_false
    Shared03.fact5) (dec_false Shared03.fact10) (dec_false Shared03.fact11) (dec_true
    Shared03.fact22) (dec_false Shared03.fact7) (dec_true Shared03.fact34)

/-- Existence of the indicated topological profile. -/
theorem existsRow1038 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671154175 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.Butterfly), inferInstance, realises1038⟩
-- 111111110010000010010000000101: bridge-tree-plank

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1090 : (T0Space TopologyByExample.BridgeProfiles.Plank) ∧ (T1Space
    TopologyByExample.BridgeProfiles.Plank) ∧ (T2Space TopologyByExample.BridgeProfiles.Plank) ∧
    (T25Space TopologyByExample.BridgeProfiles.Plank) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.BridgeProfiles.Plank) ∧
    (RegularSpace TopologyByExample.BridgeProfiles.Plank) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.Plank) ∧ (NormalSpace TopologyByExample.BridgeProfiles.Plank)
    ∧ (¬(CompletelyNormalSpace TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.Plank) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Plank) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Plank) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Plank) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.Plank)) ∧ (ParacompactSpace
    TopologyByExample.BridgeProfiles.Plank) := ⟨fact1943, fact1945, fact1944, fact1950, fact1949,
    fact1951, fact1948, fact1946, fact1942, fact1952, fact1953, fact1958, fact1959, fact1960,
    fact1961, fact1964, fact1941, fact1955, fact1966, fact1954, fact1967, fact1968, fact1970,
    fact1971, fact1963, fact1972, fact1973, fact1974, fact1975, fact1976⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1090 : Core.studyRow (TopologyByExample.BridgeProfiles.Plank) = (fun i ↦
    (671679743 : Nat).testBit i.val) :=
  Core.mk_realises 671679743 (dec_true fact1943) (dec_true fact1945) (dec_true fact1944) (dec_true
    fact1950) (dec_true fact1949) (dec_true fact1951) (dec_true fact1948) (dec_true fact1946)
    (dec_false fact1942) (dec_false fact1952) (dec_true fact1953) (dec_false fact1958) (dec_false
    fact1959) (dec_false fact1960) (dec_false fact1961) (dec_false fact1964) (dec_true fact1941)
    (dec_false fact1955) (dec_false fact1966) (dec_true fact1954) (dec_false fact1967) (dec_false
    fact1968) (dec_false fact1970) (dec_false fact1971) (dec_false fact1963) (dec_false fact1972)
    (dec_false fact1973) (dec_true fact1974) (dec_false fact1975) (dec_true fact1976)

/-- Existence of the indicated topological profile. -/
theorem existsRow1090 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671679743 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.Plank), inferInstance, realises1090⟩
-- 111111111010000010010000000101: bridge-tree-omega-one-plus-one

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1091 : (T0Space TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (T1Space
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (T2Space
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (T25Space
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (RegularSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (NormalSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (CompletelyNormalSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal))
    ∧ (TopologyByExample.BiconnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧
    (¬(TopologyByExample.HasDispersionPoint TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TopologyByExample.StronglyConnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)
    ∧ (¬(TotallyDisconnectedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TotallySeparatedSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(ZeroDimensionalSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TopologyByExample.ScatteredSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(DiscreteTopology TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TopologicalSpace.MetrizableSpace TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal)) ∧ (ParacompactSpace
    TopologyByExample.BridgeProfiles.ClosedOrdinal) := ⟨fact1979, fact1978, fact1977, fact1985,
    fact1984, fact1986, fact1983, fact1981, fact1980, fact1987, fact1989, fact1994, fact1995,
    fact1996, fact1997, fact2000, fact1988, fact1991, fact2002, fact1990, fact2003, fact2004,
    fact2006, fact2007, fact1999, fact1998, fact2008, fact2009, fact2010, fact2011⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1091 : Core.studyRow (TopologyByExample.BridgeProfiles.ClosedOrdinal) = (fun i ↦
    (671679999 : Nat).testBit i.val) :=
  Core.mk_realises 671679999 (dec_true fact1979) (dec_true fact1978) (dec_true fact1977) (dec_true
    fact1985) (dec_true fact1984) (dec_true fact1986) (dec_true fact1983) (dec_true fact1981)
    (dec_true fact1980) (dec_false fact1987) (dec_true fact1989) (dec_false fact1994) (dec_false
    fact1995) (dec_false fact1996) (dec_false fact1997) (dec_false fact2000) (dec_true fact1988)
    (dec_false fact1991) (dec_false fact2002) (dec_true fact1990) (dec_false fact2003) (dec_false
    fact2004) (dec_false fact2006) (dec_false fact2007) (dec_false fact1999) (dec_false fact1998)
    (dec_false fact2008) (dec_true fact2009) (dec_false fact2010) (dec_true fact2011)

/-- Existence of the indicated topological profile. -/
theorem existsRow1091 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671679999 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.ClosedOrdinal), inferInstance, realises1091⟩
-- 111111111110000010010000000101: bridge-tree-point

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1092 : (T0Space TopologyByExample.BridgeProfiles.Point) ∧ (T1Space
    TopologyByExample.BridgeProfiles.Point) ∧ (T2Space TopologyByExample.BridgeProfiles.Point) ∧
    (T25Space TopologyByExample.BridgeProfiles.Point) ∧
    (TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.BridgeProfiles.Point) ∧
    (RegularSpace TopologyByExample.BridgeProfiles.Point) ∧ (CompletelyRegularSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (NormalSpace TopologyByExample.BridgeProfiles.Point)
    ∧ (CompletelyNormalSpace TopologyByExample.BridgeProfiles.Point) ∧ (PerfectlyNormalSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (PreconnectedSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologyByExample.ArcConnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(LocallyConnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(LocallyPathConnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (TopologyByExample.BiconnectedSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(DiscreteTopology
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologicalSpace.MetrizableSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (TopologyByExample.CountablyMetacompactSpace
    TopologyByExample.BridgeProfiles.Point) ∧ (¬(CompactSpace
    TopologyByExample.BridgeProfiles.Point)) ∧ (ParacompactSpace
    TopologyByExample.BridgeProfiles.Point) := ⟨fact2014, fact2013, fact2012, fact2021, fact2020,
    fact2022, fact2019, fact2016, fact2023, fact2017, fact2025, fact2030, fact2031, fact2032,
    fact2035, fact2036, fact2024, fact2027, fact2038, fact2026, fact2039, fact2040, fact2041,
    fact2042, fact2034, fact2033, fact2043, fact2045, fact2046, fact2015⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1092 : Core.studyRow (TopologyByExample.BridgeProfiles.Point) = (fun i ↦
    (671680511 : Nat).testBit i.val) :=
  Core.mk_realises 671680511 (dec_true fact2014) (dec_true fact2013) (dec_true fact2012) (dec_true
    fact2021) (dec_true fact2020) (dec_true fact2022) (dec_true fact2019) (dec_true fact2016)
    (dec_true fact2023) (dec_true fact2017) (dec_true fact2025) (dec_false fact2030) (dec_false
    fact2031) (dec_false fact2032) (dec_false fact2035) (dec_false fact2036) (dec_true fact2024)
    (dec_false fact2027) (dec_false fact2038) (dec_true fact2026) (dec_false fact2039) (dec_false
    fact2040) (dec_false fact2041) (dec_false fact2042) (dec_false fact2034) (dec_false fact2033)
    (dec_false fact2043) (dec_true fact2045) (dec_false fact2046) (dec_true fact2015)

/-- Existence of the indicated topological profile. -/
theorem existsRow1092 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (671680511 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.BridgeProfiles.Point), inferInstance, realises1092⟩
-- 100000000000000000000000000111: wedge(cantor-set, closed-extension(cantor-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1164 : (T0Space (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(PreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))))
    ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) := ⟨fact2049, fact2051, fact2053, fact2055,
    fact2057, fact2059, fact2061, fact2067, fact2071, fact2073, fact2074, fact2075, fact2076,
    fact2077, fact2078, fact2079, fact2080, fact2081, fact2082, fact2084, fact2086, fact2088,
    fact2090, fact2091, fact2092, fact2094, fact2096, fact2101, fact2103, fact2105⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1164 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.ClosedExtension (ℕ → Bool))) = (fun i ↦ (939524097 : Nat).testBit i.val) :=
  Core.mk_realises 939524097 (dec_true fact2049) (dec_false fact2051) (dec_false fact2053)
    (dec_false fact2055) (dec_false fact2057) (dec_false fact2059) (dec_false fact2061) (dec_false
    fact2067) (dec_false fact2071) (dec_false fact2073) (dec_false fact2074) (dec_false fact2075)
    (dec_false fact2076) (dec_false fact2077) (dec_false fact2078) (dec_false fact2079) (dec_false
    fact2080) (dec_false fact2081) (dec_false fact2082) (dec_false fact2084) (dec_false fact2086)
    (dec_false fact2088) (dec_false fact2090) (dec_false fact2091) (dec_false fact2092) (dec_false
    fact2094) (dec_false fact2096) (dec_true fact2101) (dec_true fact2103) (dec_true fact2105)

/-- Existence of the indicated topological profile. -/
theorem existsRow1164 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524097 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.ClosedExtension (ℕ → Bool))),
    inferInstance, realises1164⟩
-- 000000011000000000000000000111: wedge(cantor-set, open-extension(indiscrete-pair))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1170 : (¬(T0Space (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ
    → Bool) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ →
    Bool) (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤)))) := ⟨fact2106, fact2107, fact2108,
    fact2109, fact2110, fact2111, fact2112, fact2113, fact2114, fact2115, fact2116, fact2117,
    fact2118, fact2119, fact2120, fact2121, fact2122, fact2123, fact2124, fact2125, fact2126,
    fact2127, fact2128, fact2129, fact2130, fact2131, fact2132, fact2133, fact2135, fact2136⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1170 : Core.studyRow (TopologyByExample.ClosedPointWedge (ℕ → Bool)
    (TopologyByExample.OpenExtension (WithTopology Bool ⊤))) = (fun i ↦ (939524480 : Nat).testBit
    i.val) :=
  Core.mk_realises 939524480 (dec_false fact2106) (dec_false fact2107) (dec_false fact2108)
    (dec_false fact2109) (dec_false fact2110) (dec_false fact2111) (dec_false fact2112) (dec_true
    fact2113) (dec_true fact2114) (dec_false fact2115) (dec_false fact2116) (dec_false fact2117)
    (dec_false fact2118) (dec_false fact2119) (dec_false fact2120) (dec_false fact2121) (dec_false
    fact2122) (dec_false fact2123) (dec_false fact2124) (dec_false fact2125) (dec_false fact2126)
    (dec_false fact2127) (dec_false fact2128) (dec_false fact2129) (dec_false fact2130) (dec_false
    fact2131) (dec_false fact2132) (dec_true fact2133) (dec_true fact2135) (dec_true fact2136)

/-- Existence of the indicated topological profile. -/
theorem existsRow1170 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524480 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (ℕ → Bool) (TopologyByExample.OpenExtension (WithTopology
    Bool ⊤))), inferInstance, realises1170⟩
-- 100000011000000000000000000111: sum(cantor-set, sierpinski-space)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1171 : (T0Space ((ℕ → Bool) ⊕ (Prop))) ∧ (¬(T1Space ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(T2Space ((ℕ → Bool) ⊕ (Prop)))) ∧ (¬(T25Space ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ⊕ (Prop)))) ∧ (¬(RegularSpace ((ℕ →
    Bool) ⊕ (Prop)))) ∧ (¬(CompletelyRegularSpace ((ℕ → Bool) ⊕ (Prop)))) ∧ (NormalSpace ((ℕ →
    Bool) ⊕ (Prop))) ∧ (CompletelyNormalSpace ((ℕ → Bool) ⊕ (Prop))) ∧ (¬(PerfectlyNormalSpace ((ℕ
    → Bool) ⊕ (Prop)))) ∧ (¬(PreconnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧ (¬(LocallyConnectedSpace ((ℕ →
    Bool) ⊕ (Prop)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ → Bool) ⊕ (Prop)))) ∧ (¬(TotallySeparatedSpace ((ℕ → Bool) ⊕
    (Prop)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ⊕ (Prop)))) ∧ (¬(DiscreteTopology ((ℕ → Bool) ⊕
    (Prop)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ⊕ (Prop)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ⊕ (Prop))) ∧ (CompactSpace ((ℕ → Bool)
    ⊕ (Prop))) ∧ (ParacompactSpace ((ℕ → Bool) ⊕ (Prop))) := ⟨fact2137, fact2138, fact2139,
    fact2140, fact2141, fact2142, fact2143, fact2144, fact2145, fact2146, fact2148, fact2149,
    fact2150, fact2151, fact2152, fact2153, fact2154, fact2155, fact2156, fact2157, fact2158,
    fact2159, fact2160, fact2161, fact2162, fact2163, fact2164, fact2165, fact2166, fact2167⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1171 : Core.studyRow ((ℕ → Bool) ⊕ (Prop)) = (fun i ↦ (939524481 : Nat).testBit
    i.val) :=
  Core.mk_realises 939524481 (dec_true fact2137) (dec_false fact2138) (dec_false fact2139)
    (dec_false fact2140) (dec_false fact2141) (dec_false fact2142) (dec_false fact2143) (dec_true
    fact2144) (dec_true fact2145) (dec_false fact2146) (dec_false fact2148) (dec_false fact2149)
    (dec_false fact2150) (dec_false fact2151) (dec_false fact2152) (dec_false fact2153) (dec_false
    fact2154) (dec_false fact2155) (dec_false fact2156) (dec_false fact2157) (dec_false fact2158)
    (dec_false fact2159) (dec_false fact2160) (dec_false fact2161) (dec_false fact2162) (dec_false
    fact2163) (dec_false fact2164) (dec_true fact2165) (dec_true fact2166) (dec_true fact2167)

/-- Existence of the indicated topological profile. -/
theorem existsRow1171 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524481 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) ⊕ (Prop)), inferInstance, realises1171⟩
-- 111111111000000000000000000111: sum(cantor-set, long-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1173 : (T0Space ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (T1Space
    ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (T2Space ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (T25Space ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (RegularSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (CompletelyRegularSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (NormalSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (CompletelyNormalSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) ∧ (¬(PerfectlyNormalSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(PreconnectedSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ →
    Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyConnectedSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ
    → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallyDisconnectedSpace ((ℕ →
    Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(TotallySeparatedSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(DiscreteTopology ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool)
    ⊕ (OnePoint TopologyByExample.OpenLongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay))) ∧ (CompactSpace ((ℕ → Bool) ⊕
    (OnePoint TopologyByExample.OpenLongRay))) ∧ (ParacompactSpace ((ℕ → Bool) ⊕ (OnePoint
    TopologyByExample.OpenLongRay))) := ⟨fact2168, fact2169, fact2170, fact2171, fact2172,
    fact2173, fact2174, fact2175, fact2176, fact2177, fact2178, fact2179, fact2180, fact2181,
    fact2182, fact2183, fact2184, fact2186, fact2187, fact2185, fact2188, fact2189, fact2190,
    fact2191, fact2192, fact2193, fact2194, fact2195, fact2196, fact2197⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1173 : Core.studyRow ((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)) =
    (fun i ↦ (939524607 : Nat).testBit i.val) :=
  Core.mk_realises 939524607 (dec_true fact2168) (dec_true fact2169) (dec_true fact2170) (dec_true
    fact2171) (dec_true fact2172) (dec_true fact2173) (dec_true fact2174) (dec_true fact2175)
    (dec_true fact2176) (dec_false fact2177) (dec_false fact2178) (dec_false fact2179) (dec_false
    fact2180) (dec_false fact2181) (dec_false fact2182) (dec_false fact2183) (dec_false fact2184)
    (dec_false fact2186) (dec_false fact2187) (dec_false fact2185) (dec_false fact2188) (dec_false
    fact2189) (dec_false fact2190) (dec_false fact2191) (dec_false fact2192) (dec_false fact2193)
    (dec_false fact2194) (dec_true fact2195) (dec_true fact2196) (dec_true fact2197)

/-- Existence of the indicated topological profile. -/
theorem existsRow1173 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939524607 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) ⊕ (OnePoint TopologyByExample.OpenLongRay)), inferInstance, realises1173⟩
-- 000001111100000000000000000111: indiscrete-loop-blowup(cantor-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1174 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(T25Space
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧ (CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧ (PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧ (¬(PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (¬(LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (ℕ → Bool)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ →
    Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (ℕ → Bool))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool))) := ⟨fact2198, fact2199,
    fact2200, fact2201, fact2202, fact2203, fact2204, fact2205, fact2206, fact2208, fact2209,
    fact2210, fact2211, fact2212, fact2213, fact2214, fact2215, fact2216, fact2217, fact2218,
    fact2219, fact2220, fact2221, fact2222, fact2223, fact2224, fact2225, fact2226, fact2227,
    fact2228⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1174 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)) = (fun i
    ↦ (939525088 : Nat).testBit i.val) :=
  Core.mk_realises 939525088 (dec_false fact2198) (dec_false fact2199) (dec_false fact2200)
    (dec_false fact2201) (dec_false fact2202) (dec_true fact2203) (dec_true fact2204) (dec_true
    fact2205) (dec_true fact2206) (dec_true fact2208) (dec_false fact2209) (dec_false fact2210)
    (dec_false fact2211) (dec_false fact2212) (dec_false fact2213) (dec_false fact2214) (dec_false
    fact2215) (dec_false fact2216) (dec_false fact2217) (dec_false fact2218) (dec_false fact2219)
    (dec_false fact2220) (dec_false fact2221) (dec_false fact2222) (dec_false fact2223) (dec_false
    fact2224) (dec_false fact2225) (dec_true fact2226) (dec_true fact2227) (dec_true fact2228)

/-- Existence of the indicated topological profile. -/
theorem existsRow1174 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525088 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (ℕ → Bool)), inferInstance, realises1174⟩
-- 000000010010000000000000000111: wedge(closed-long-ray, indiscrete-loop-blowup(integer-broom))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1179 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom)))) := ⟨fact2229, fact2230, fact2231, fact2232, fact2233,
    fact2234, fact2235, fact2236, fact2237, fact2238, fact2239, fact2240, fact2241, fact2242,
    fact2243, fact2244, fact2245, fact2246, fact2247, fact2248, fact2249, fact2250, fact2251,
    fact2252, fact2253, fact2254, fact2255, fact2256, fact2257, fact2258⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1179 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.IntegerBroom))) = (fun i ↦ (939525248 : Nat).testBit i.val) :=
  Core.mk_realises 939525248 (dec_false fact2229) (dec_false fact2230) (dec_false fact2231)
    (dec_false fact2232) (dec_false fact2233) (dec_false fact2234) (dec_false fact2235) (dec_true
    fact2236) (dec_false fact2237) (dec_false fact2238) (dec_true fact2239) (dec_false fact2240)
    (dec_false fact2241) (dec_false fact2242) (dec_false fact2243) (dec_false fact2244) (dec_false
    fact2245) (dec_false fact2246) (dec_false fact2247) (dec_false fact2248) (dec_false fact2249)
    (dec_false fact2250) (dec_false fact2251) (dec_false fact2252) (dec_false fact2253) (dec_false
    fact2254) (dec_false fact2255) (dec_true fact2256) (dec_true fact2257) (dec_true fact2258)

/-- Existence of the indicated topological profile. -/
theorem existsRow1179 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525248 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.IntegerBroom))), inferInstance,
    realises1179⟩
-- 100000010010000000000000000111: wedge(closed-long-ray, integer-broom)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1180 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IntegerBroom))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IntegerBroom))) := ⟨fact2259, fact2260,
    fact2261, fact2262, fact2263, fact2264, fact2265, fact2266, fact2267, fact2268, fact2269,
    fact2270, fact2271, fact2272, fact2273, fact2274, fact2275, fact2276, fact2277, fact2278,
    fact2279, fact2280, fact2281, fact2282, fact2283, fact2284, fact2285, fact2286, fact2287,
    fact2288⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1180 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IntegerBroom)) = (fun i ↦ (939525249 :
    Nat).testBit i.val) :=
  Core.mk_realises 939525249 (dec_true fact2259) (dec_false fact2260) (dec_false fact2261)
    (dec_false fact2262) (dec_false fact2263) (dec_false fact2264) (dec_false fact2265) (dec_true
    fact2266) (dec_false fact2267) (dec_false fact2268) (dec_true fact2269) (dec_false fact2270)
    (dec_false fact2271) (dec_false fact2272) (dec_false fact2273) (dec_false fact2274) (dec_false
    fact2275) (dec_false fact2276) (dec_false fact2277) (dec_false fact2278) (dec_false fact2279)
    (dec_false fact2280) (dec_false fact2281) (dec_false fact2282) (dec_false fact2283) (dec_false
    fact2284) (dec_false fact2285) (dec_true fact2286) (dec_true fact2287) (dec_true fact2288)

/-- Existence of the indicated topological profile. -/
theorem existsRow1180 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525249 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IntegerBroom)), inferInstance, realises1180⟩
-- 111111110010000000000000000111: product(closed-long-ray, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1182 : (T0Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle))) ∧ (T1Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle))) ∧ (T2Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle))) ∧ (T25Space ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧ (RegularSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧ (CompletelyRegularSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧ (NormalSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧
    (¬(CompletelyNormalSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(PerfectlyNormalSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(LocallyPathConnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(TotallyDisconnectedSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    ((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologyByExample.ScatteredSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology ((OnePoint TopologyByExample.LongRay)
    × (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)))) ∧ (TopologyByExample.CountablyMetacompactSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧ (CompactSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace ((OnePoint
    TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle))) := ⟨fact2289, fact2290,
    fact2291, fact2292, fact2293, fact2294, fact2295, fact2298, fact2300, fact2301, fact2302,
    fact2303, fact2304, fact2305, fact2306, fact2307, fact2308, fact2309, fact2310, fact2311,
    fact2312, fact2313, fact2314, fact2315, fact2316, fact2317, fact2318, fact2319, fact2320,
    fact2321⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1182 : Core.studyRow ((OnePoint TopologyByExample.LongRay) ×
    (TopologyByExample.WarsawCircle)) = (fun i ↦ (939525375 : Nat).testBit i.val) :=
  Core.mk_realises 939525375 (dec_true fact2289) (dec_true fact2290) (dec_true fact2291) (dec_true
    fact2292) (dec_true fact2293) (dec_true fact2294) (dec_true fact2295) (dec_true fact2298)
    (dec_false fact2300) (dec_false fact2301) (dec_true fact2302) (dec_false fact2303) (dec_false
    fact2304) (dec_false fact2305) (dec_false fact2306) (dec_false fact2307) (dec_false fact2308)
    (dec_false fact2309) (dec_false fact2310) (dec_false fact2311) (dec_false fact2312) (dec_false
    fact2313) (dec_false fact2314) (dec_false fact2315) (dec_false fact2316) (dec_false fact2317)
    (dec_false fact2318) (dec_true fact2319) (dec_true fact2320) (dec_true fact2321)

/-- Existence of the indicated topological profile. -/
theorem existsRow1182 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525375 : Nat).testBit i.val) :=
  ⟨((OnePoint TopologyByExample.LongRay) × (TopologyByExample.WarsawCircle)), inferInstance,
    realises1182⟩
-- 000001111010000000000000000111: wedge(closed-long-ray, indiscrete-loop-blowup(warsaw-circle))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1185 : (¬(T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧ (RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle)))) := ⟨fact2323, fact2324, fact2325, fact2326, fact2327,
    fact2328, fact2329, fact2330, fact2331, fact2332, fact2333, fact2334, fact2335, fact2336,
    fact2337, fact2338, fact2339, fact2340, fact2341, fact2342, fact2343, fact2344, fact2345,
    fact2346, fact2347, fact2348, fact2349, fact2350, fact2351, fact2352⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1185 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.WarsawCircle))) = (fun i ↦ (939525600 : Nat).testBit i.val) :=
  Core.mk_realises 939525600 (dec_false fact2323) (dec_false fact2324) (dec_false fact2325)
    (dec_false fact2326) (dec_false fact2327) (dec_true fact2328) (dec_true fact2329) (dec_true
    fact2330) (dec_true fact2331) (dec_false fact2332) (dec_true fact2333) (dec_false fact2334)
    (dec_false fact2335) (dec_false fact2336) (dec_false fact2337) (dec_false fact2338) (dec_false
    fact2339) (dec_false fact2340) (dec_false fact2341) (dec_false fact2342) (dec_false fact2343)
    (dec_false fact2344) (dec_false fact2345) (dec_false fact2346) (dec_false fact2347) (dec_false
    fact2348) (dec_false fact2349) (dec_true fact2350) (dec_true fact2351) (dec_true fact2352)

/-- Existence of the indicated topological profile. -/
theorem existsRow1185 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525600 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.WarsawCircle))), inferInstance,
    realises1185⟩
-- 111111111010000000000000000111: wedge(closed-long-ray, warsaw-circle)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1186 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧ (T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧ (T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧
    (CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.WarsawCircle))) := ⟨fact2353, fact2354,
    fact2355, fact2356, fact2357, fact2358, fact2359, fact2360, fact2361, fact2362, fact2363,
    fact2364, fact2365, fact2366, fact2367, fact2368, fact2369, fact2370, fact2371, fact2372,
    fact2373, fact2374, fact2375, fact2376, fact2377, fact2378, fact2379, fact2380, fact2381,
    fact2382⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1186 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.WarsawCircle)) = (fun i ↦ (939525631 :
    Nat).testBit i.val) :=
  Core.mk_realises 939525631 (dec_true fact2353) (dec_true fact2354) (dec_true fact2355) (dec_true
    fact2356) (dec_true fact2357) (dec_true fact2358) (dec_true fact2359) (dec_true fact2360)
    (dec_true fact2361) (dec_false fact2362) (dec_true fact2363) (dec_false fact2364) (dec_false
    fact2365) (dec_false fact2366) (dec_false fact2367) (dec_false fact2368) (dec_false fact2369)
    (dec_false fact2370) (dec_false fact2371) (dec_false fact2372) (dec_false fact2373) (dec_false
    fact2374) (dec_false fact2375) (dec_false fact2376) (dec_false fact2377) (dec_false fact2378)
    (dec_false fact2379) (dec_true fact2380) (dec_true fact2381) (dec_true fact2382)

/-- Existence of the indicated topological profile. -/
theorem existsRow1186 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939525631 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.WarsawCircle)), inferInstance, realises1186⟩
-- 100000000010010000000000000111: wedge(closed-long-ray, overlapping-interval)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1224 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(NormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval))) := ⟨fact2383, fact2384, fact2385, fact2386, fact2387,
    fact2388, fact2389, fact2390, fact2391, fact2392, fact2393, fact2394, fact2395, fact2396,
    fact2397, fact2398, fact2399, fact2400, fact2401, fact2402, fact2403, fact2404, fact2405,
    fact2406, fact2407, fact2408, fact2409, fact2410, fact2411, fact2412⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1224 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OverlappingInterval)) = (fun i ↦ (939533313 :
    Nat).testBit i.val) :=
  Core.mk_realises 939533313 (dec_true fact2383) (dec_false fact2384) (dec_false fact2385)
    (dec_false fact2386) (dec_false fact2387) (dec_false fact2388) (dec_false fact2389) (dec_false
    fact2390) (dec_false fact2391) (dec_false fact2392) (dec_true fact2393) (dec_false fact2394)
    (dec_false fact2395) (dec_true fact2396) (dec_false fact2397) (dec_false fact2398) (dec_false
    fact2399) (dec_false fact2400) (dec_false fact2401) (dec_false fact2402) (dec_false fact2403)
    (dec_false fact2404) (dec_false fact2405) (dec_false fact2406) (dec_false fact2407) (dec_false
    fact2408) (dec_false fact2409) (dec_true fact2410) (dec_true fact2411) (dec_true fact2412)

/-- Existence of the indicated topological profile. -/
theorem existsRow1224 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533313 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OverlappingInterval)), inferInstance, realises1224⟩
-- 000000010010010000000000000111: indiscrete-loop-blowup(wedge(closed-long-ray, poset-two-zeros))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1226 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (PreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) := ⟨fact2414, fact2415,
    fact2421, fact2422, fact2423, fact2420, fact2425, fact2427, fact2429, fact2431, fact2433,
    fact2435, fact2437, fact2439, fact2441, fact2442, fact2443, fact2444, fact2445, fact2446,
    fact2447, fact2448, fact2449, fact2450, fact2451, fact2452, fact2453, fact2455, fact2457,
    fact2459⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1226 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))) = (fun i ↦ (939533440 : Nat).testBit i.val) :=
  Core.mk_realises 939533440 (dec_false fact2414) (dec_false fact2415) (dec_false fact2421)
    (dec_false fact2422) (dec_false fact2423) (dec_false fact2420) (dec_false fact2425) (dec_true
    fact2427) (dec_false fact2429) (dec_false fact2431) (dec_true fact2433) (dec_false fact2435)
    (dec_false fact2437) (dec_true fact2439) (dec_false fact2441) (dec_false fact2442) (dec_false
    fact2443) (dec_false fact2444) (dec_false fact2445) (dec_false fact2446) (dec_false fact2447)
    (dec_false fact2448) (dec_false fact2449) (dec_false fact2450) (dec_false fact2451) (dec_false
    fact2452) (dec_false fact2453) (dec_true fact2455) (dec_true fact2457) (dec_true fact2459)

/-- Existence of the indicated topological profile. -/
theorem existsRow1226 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533440 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))), inferInstance, realises1226⟩
-- 100000010010010000000000000111: wedge(closed-long-ray, poset-two-zeros)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1227 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)))) ∧ (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros))) := ⟨fact2460,
    fact2461, fact2462, fact2463, fact2464, fact2419, fact2424, fact2426, fact2428, fact2430,
    fact2432, fact2434, fact2436, fact2438, fact2440, fact2465, fact2466, fact2467, fact2468,
    fact2469, fact2470, fact2471, fact2472, fact2473, fact2474, fact2475, fact2476, fact2454,
    fact2456, fact2458⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1227 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.PosetTwoZeros)) = (fun i ↦ (939533441 :
    Nat).testBit i.val) :=
  Core.mk_realises 939533441 (dec_true fact2460) (dec_false fact2461) (dec_false fact2462)
    (dec_false fact2463) (dec_false fact2464) (dec_false fact2419) (dec_false fact2424) (dec_true
    fact2426) (dec_false fact2428) (dec_false fact2430) (dec_true fact2432) (dec_false fact2434)
    (dec_false fact2436) (dec_true fact2438) (dec_false fact2440) (dec_false fact2465) (dec_false
    fact2466) (dec_false fact2467) (dec_false fact2468) (dec_false fact2469) (dec_false fact2470)
    (dec_false fact2471) (dec_false fact2472) (dec_false fact2473) (dec_false fact2474) (dec_false
    fact2475) (dec_false fact2476) (dec_true fact2454) (dec_true fact2456) (dec_true fact2458)

/-- Existence of the indicated topological profile. -/
theorem existsRow1227 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533441 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.PosetTwoZeros)), inferInstance, realises1227⟩
-- 000001110010010000000000000111: indiscrete-loop-blowup(product(unit-interval, closed-long-ray))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1228 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay))))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))))) ∧ (¬(T2Space
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.PathPreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval)
    × (OnePoint TopologyByExample.LongRay))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (ParacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) := ⟨fact2478, fact2479, fact2480, fact2481, fact2482, fact2484,
    fact2486, fact2488, fact2490, fact2492, fact2494, fact2496, fact2498, fact2500, fact2502,
    fact2503, fact2504, fact2505, fact2506, fact2507, fact2508, fact2509, fact2510, fact2511,
    fact2512, fact2513, fact2514, fact2516, fact2518, fact2520⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1228 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay))) = (fun i ↦ (939533536 : Nat).testBit i.val) :=
  Core.mk_realises 939533536 (dec_false fact2478) (dec_false fact2479) (dec_false fact2480)
    (dec_false fact2481) (dec_false fact2482) (dec_true fact2484) (dec_true fact2486) (dec_true
    fact2488) (dec_false fact2490) (dec_false fact2492) (dec_true fact2494) (dec_false fact2496)
    (dec_false fact2498) (dec_true fact2500) (dec_false fact2502) (dec_false fact2503) (dec_false
    fact2504) (dec_false fact2505) (dec_false fact2506) (dec_false fact2507) (dec_false fact2508)
    (dec_false fact2509) (dec_false fact2510) (dec_false fact2511) (dec_false fact2512) (dec_false
    fact2513) (dec_false fact2514) (dec_true fact2516) (dec_true fact2518) (dec_true fact2520)

/-- Existence of the indicated topological profile. -/
theorem existsRow1228 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533536 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))), inferInstance, realises1228⟩
-- 111111110010010000000000000111: product(unit-interval, closed-long-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1229 : (T0Space ((unitInterval) × (OnePoint TopologyByExample.LongRay))) ∧ (T1Space
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))) ∧ (T2Space ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (T25Space ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (TopologyByExample.FunctionallyHausdorffSpace ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay))) ∧ (RegularSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (CompletelyRegularSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (NormalSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(CompletelyNormalSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(PerfectlyNormalSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (PreconnectedSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (LocallyConnectedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay))) ∧ (¬(LocallyPathConnectedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((unitInterval) ×
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallyDisconnectedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallySeparatedSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(ZeroDimensionalSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(DiscreteTopology ((unitInterval)
    × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace ((unitInterval)
    × (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    ((unitInterval) × (OnePoint TopologyByExample.LongRay)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (CompactSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) ∧ (ParacompactSpace ((unitInterval) × (OnePoint
    TopologyByExample.LongRay))) := ⟨fact2521, fact2522, fact2523, fact2524, fact2525, fact2483,
    fact2485, fact2487, fact2489, fact2491, fact2493, fact2495, fact2497, fact2499, fact2501,
    fact2526, fact2527, fact2528, fact2529, fact2530, fact2531, fact2532, fact2533, fact2534,
    fact2535, fact2536, fact2537, fact2515, fact2517, fact2519⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1229 : Core.studyRow ((unitInterval) × (OnePoint TopologyByExample.LongRay)) =
    (fun i ↦ (939533567 : Nat).testBit i.val) :=
  Core.mk_realises 939533567 (dec_true fact2521) (dec_true fact2522) (dec_true fact2523) (dec_true
    fact2524) (dec_true fact2525) (dec_true fact2483) (dec_true fact2485) (dec_true fact2487)
    (dec_false fact2489) (dec_false fact2491) (dec_true fact2493) (dec_false fact2495) (dec_false
    fact2497) (dec_true fact2499) (dec_false fact2501) (dec_false fact2526) (dec_false fact2527)
    (dec_false fact2528) (dec_false fact2529) (dec_false fact2530) (dec_false fact2531) (dec_false
    fact2532) (dec_false fact2533) (dec_false fact2534) (dec_false fact2535) (dec_false fact2536)
    (dec_false fact2537) (dec_true fact2515) (dec_true fact2517) (dec_true fact2519)

/-- Existence of the indicated topological profile. -/
theorem existsRow1229 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533567 : Nat).testBit i.val) :=
  ⟨((unitInterval) × (OnePoint TopologyByExample.LongRay)), inferInstance, realises1229⟩
-- 100000011010010000000000000111: wedge(closed-long-ray, open-extension(closed-long-ray))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1231 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(T1Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(T25Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (NormalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (OnePoint TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay)))) := ⟨fact2540, fact2542, fact2544, fact2546, fact2548, fact2550,
    fact2552, fact2554, fact2556, fact2557, fact2559, fact2560, fact2561, fact2563, fact2564,
    fact2565, fact2567, fact2568, fact2569, fact2570, fact2571, fact2572, fact2573, fact2574,
    fact2575, fact2576, fact2577, fact2580, fact2582, fact2584⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1231 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.LongRay) (TopologyByExample.OpenExtension (OnePoint
    TopologyByExample.LongRay))) = (fun i ↦ (939533697 : Nat).testBit i.val) :=
  Core.mk_realises 939533697 (dec_true fact2540) (dec_false fact2542) (dec_false fact2544)
    (dec_false fact2546) (dec_false fact2548) (dec_false fact2550) (dec_false fact2552) (dec_true
    fact2554) (dec_true fact2556) (dec_false fact2557) (dec_true fact2559) (dec_false fact2560)
    (dec_false fact2561) (dec_true fact2563) (dec_false fact2564) (dec_false fact2565) (dec_false
    fact2567) (dec_false fact2568) (dec_false fact2569) (dec_false fact2570) (dec_false fact2571)
    (dec_false fact2572) (dec_false fact2573) (dec_false fact2574) (dec_false fact2575) (dec_false
    fact2576) (dec_false fact2577) (dec_true fact2580) (dec_true fact2582) (dec_true fact2584)

/-- Existence of the indicated topological profile. -/
theorem existsRow1231 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533697 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.LongRay)
    (TopologyByExample.OpenExtension (OnePoint TopologyByExample.LongRay))), inferInstance,
    realises1231⟩
-- 000001111010010000000000000111: indiscrete-loop-blowup(closed-long-ray)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1232 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧ (RegularSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) ∧
    (CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) ∧ (NormalSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) ∧ (CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (LocallyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (OnePoint TopologyByExample.LongRay)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay))) := ⟨Shared03.fact353, Shared03.fact354, Shared03.fact355,
    Shared03.fact356, Shared03.fact357, Shared03.fact367, Shared03.fact347, Shared03.fact364,
    Shared03.fact345, fact1642, Shared03.fact352, Shared03.fact365, Shared03.fact340, fact1647,
    Shared03.fact362, Shared03.fact360, Shared03.fact341, Shared03.fact359, fact1651, fact1655,
    fact1657, fact1659, fact1661, fact1663, fact1665, fact1667, fact1669, fact1671, fact2585,
    fact1674⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1232 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp (OnePoint
    TopologyByExample.LongRay)) = (fun i ↦ (939533792 : Nat).testBit i.val) :=
  Core.mk_realises 939533792 (dec_false Shared03.fact353) (dec_false Shared03.fact354) (dec_false
    Shared03.fact355) (dec_false Shared03.fact356) (dec_false Shared03.fact357) (dec_true
    Shared03.fact367) (dec_true Shared03.fact347) (dec_true Shared03.fact364) (dec_true
    Shared03.fact345) (dec_false fact1642) (dec_true Shared03.fact352) (dec_false Shared03.fact365)
    (dec_false Shared03.fact340) (dec_true fact1647) (dec_false Shared03.fact362) (dec_false
    Shared03.fact360) (dec_false Shared03.fact341) (dec_false Shared03.fact359) (dec_false
    fact1651) (dec_false fact1655) (dec_false fact1657) (dec_false fact1659) (dec_false fact1661)
    (dec_false fact1663) (dec_false fact1665) (dec_false fact1667) (dec_false fact1669) (dec_true
    fact1671) (dec_true fact2585) (dec_true fact1674)

/-- Existence of the indicated topological profile. -/
theorem existsRow1232 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533792 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (OnePoint TopologyByExample.LongRay)), inferInstance,
    realises1232⟩
-- 111111111010010000000000000111: closed-long-ray

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1233 : (T0Space (OnePoint TopologyByExample.LongRay)) ∧ (T1Space (OnePoint
    TopologyByExample.LongRay)) ∧ (T2Space (OnePoint TopologyByExample.LongRay)) ∧ (T25Space
    (OnePoint TopologyByExample.LongRay)) ∧ (TopologyByExample.FunctionallyHausdorffSpace (OnePoint
    TopologyByExample.LongRay)) ∧ (RegularSpace (OnePoint TopologyByExample.LongRay)) ∧
    (CompletelyRegularSpace (OnePoint TopologyByExample.LongRay)) ∧ (NormalSpace (OnePoint
    TopologyByExample.LongRay)) ∧ (CompletelyNormalSpace (OnePoint TopologyByExample.LongRay)) ∧
    (¬(PerfectlyNormalSpace (OnePoint TopologyByExample.LongRay))) ∧ (PreconnectedSpace (OnePoint
    TopologyByExample.LongRay)) ∧ (¬(TopologyByExample.PathPreconnectedSpace (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.ArcConnectedSpace (OnePoint
    TopologyByExample.LongRay))) ∧ (LocallyConnectedSpace (OnePoint TopologyByExample.LongRay)) ∧
    (¬(LocallyPathConnectedSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologyByExample.BiconnectedSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologyByExample.HasDispersionPoint (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TotallyDisconnectedSpace (OnePoint TopologyByExample.LongRay))) ∧ (¬(TotallySeparatedSpace
    (OnePoint TopologyByExample.LongRay))) ∧ (¬(ZeroDimensionalSpace (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(TopologyByExample.ScatteredSpace (OnePoint
    TopologyByExample.LongRay))) ∧ (¬(DiscreteTopology (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologicalSpace.MetrizableSpace (OnePoint TopologyByExample.LongRay))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (OnePoint TopologyByExample.LongRay))) ∧
    (TopologyByExample.CountablyMetacompactSpace (OnePoint TopologyByExample.LongRay)) ∧
    (CompactSpace (OnePoint TopologyByExample.LongRay)) ∧ (ParacompactSpace (OnePoint
    TopologyByExample.LongRay)) := ⟨Shared00.fact162, Shared00.fact167, Shared00.fact176,
    Shared00.fact192, Shared00.fact163, Shared03.fact366, Shared03.fact346, Shared03.fact363,
    Shared03.fact344, Shared00.fact143, Shared03.fact351, Shared03.fact338, Shared03.fact339,
    Shared00.fact178, Shared03.fact361, Shared00.fact177, fact2586, Shared00.fact174,
    Shared00.fact186, Shared00.fact173, Shared00.fact189, Shared00.fact191, Shared00.fact195,
    Shared00.fact184, Shared00.fact159, Shared00.fact144, Shared00.fact145, Shared00.fact158,
    Shared00.fact141, Shared00.fact181⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1233 : Core.studyRow (OnePoint TopologyByExample.LongRay) = (fun i ↦ (939533823 :
    Nat).testBit i.val) :=
  Core.mk_realises 939533823 (dec_true Shared00.fact162) (dec_true Shared00.fact167) (dec_true
    Shared00.fact176) (dec_true Shared00.fact192) (dec_true Shared00.fact163) (dec_true
    Shared03.fact366) (dec_true Shared03.fact346) (dec_true Shared03.fact363) (dec_true
    Shared03.fact344) (dec_false Shared00.fact143) (dec_true Shared03.fact351) (dec_false
    Shared03.fact338) (dec_false Shared03.fact339) (dec_true Shared00.fact178) (dec_false
    Shared03.fact361) (dec_false Shared00.fact177) (dec_false fact2586) (dec_false
    Shared00.fact174) (dec_false Shared00.fact186) (dec_false Shared00.fact173) (dec_false
    Shared00.fact189) (dec_false Shared00.fact191) (dec_false Shared00.fact195) (dec_false
    Shared00.fact184) (dec_false Shared00.fact159) (dec_false Shared00.fact144) (dec_false
    Shared00.fact145) (dec_true Shared00.fact158) (dec_true Shared00.fact141) (dec_true
    Shared00.fact181)

/-- Existence of the indicated topological profile. -/
theorem existsRow1233 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939533823 : Nat).testBit i.val) :=
  ⟨(OnePoint TopologyByExample.LongRay), inferInstance, realises1233⟩
-- 100000000011010000000000000111: wedge(long-circle, closed-extension(cantor-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1235 : (T0Space (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(T2Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(RegularSpace (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(CompletelyRegularSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) := ⟨fact2587, fact2588, fact2589, fact2590,
    fact2591, fact2592, fact2593, fact2594, fact2595, fact2596, fact2599, fact2600, fact2602,
    fact2605, fact2606, fact2608, fact2610, fact2611, fact2609, fact2612, fact2613, fact2614,
    fact2615, fact2617, fact2619, fact2620, fact2621, fact2622, fact2623, fact2624⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1235 : Core.studyRow (TopologyByExample.ClosedPointWedge (OnePoint
    TopologyByExample.OpenLongRay) (TopologyByExample.ClosedExtension (ℕ → Bool))) = (fun i ↦
    (939535361 : Nat).testBit i.val) :=
  Core.mk_realises 939535361 (dec_true fact2587) (dec_false fact2588) (dec_false fact2589)
    (dec_false fact2590) (dec_false fact2591) (dec_false fact2592) (dec_false fact2593) (dec_false
    fact2594) (dec_false fact2595) (dec_false fact2596) (dec_true fact2599) (dec_true fact2600)
    (dec_false fact2602) (dec_true fact2605) (dec_false fact2606) (dec_false fact2608) (dec_false
    fact2610) (dec_false fact2611) (dec_false fact2609) (dec_false fact2612) (dec_false fact2613)
    (dec_false fact2614) (dec_false fact2615) (dec_false fact2617) (dec_false fact2619) (dec_false
    fact2620) (dec_false fact2621) (dec_true fact2622) (dec_true fact2623) (dec_true fact2624)

/-- Existence of the indicated topological profile. -/
theorem existsRow1235 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939535361 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (OnePoint TopologyByExample.OpenLongRay)
    (TopologyByExample.ClosedExtension (ℕ → Bool))), inferInstance, realises1235⟩
-- 100000000011011000000000000111: wedge(unit-interval, closed-extension(cantor-set))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1265 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(RegularSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(CompletelyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (PreconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (¬(TopologyByExample.ArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TotallySeparatedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))))) ∧ (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.ClosedExtension (ℕ → Bool))))) ∧
    (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (CompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) := ⟨fact2625, fact2626, fact2627, fact2628,
    fact2629, fact2630, fact2631, fact2632, fact2633, fact2634, fact2635, fact2636, fact2637,
    fact2638, fact2639, fact2640, fact2642, fact2643, fact2641, fact2644, fact2645, fact2646,
    fact2647, fact2648, fact2649, fact2650, fact2651, fact2652, fact2653, fact2654⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1265 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.ClosedExtension (ℕ → Bool))) = (fun i ↦ (939551745 : Nat).testBit i.val) :=
  Core.mk_realises 939551745 (dec_true fact2625) (dec_false fact2626) (dec_false fact2627)
    (dec_false fact2628) (dec_false fact2629) (dec_false fact2630) (dec_false fact2631) (dec_false
    fact2632) (dec_false fact2633) (dec_false fact2634) (dec_true fact2635) (dec_true fact2636)
    (dec_false fact2637) (dec_true fact2638) (dec_true fact2639) (dec_false fact2640) (dec_false
    fact2642) (dec_false fact2643) (dec_false fact2641) (dec_false fact2644) (dec_false fact2645)
    (dec_false fact2646) (dec_false fact2647) (dec_false fact2648) (dec_false fact2649) (dec_false
    fact2650) (dec_false fact2651) (dec_true fact2652) (dec_true fact2653) (dec_true fact2654)

/-- Existence of the indicated topological profile. -/
theorem existsRow1265 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939551745 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.ClosedExtension (ℕ →
    Bool))), inferInstance, realises1265⟩
-- 000000000011111000000000000111: indiscrete-loop-blowup(circle-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1274 : (¬(T0Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(T1Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(T2Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(T25Space (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(RegularSpace (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins))))
    ∧ (¬(CompletelyRegularSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(NormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(CompletelyNormalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (PreconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins))) ∧
    (TopologyByExample.ArcConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins))) ∧ (LocallyConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(DiscreteTopology (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins))) ∧ (CompactSpace
    (TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins))) ∧
    (ParacompactSpace (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins))) := ⟨fact2657, fact2658, fact2665, fact2666, fact2667,
    fact2664, fact2669, fact2672, fact2674, fact2676, fact2679, fact2680, fact2681, fact2682,
    fact2683, fact2684, fact2685, fact2686, fact2687, fact2688, fact2689, fact2690, fact2691,
    fact2692, fact2693, fact2694, fact2695, fact2699, fact2700, fact2702⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1274 : Core.studyRow (TopologyByExample.IndiscreteLoopBlowUp
    (TopologyByExample.CircleTwoOrigins)) = (fun i ↦ (939555840 : Nat).testBit i.val) :=
  Core.mk_realises 939555840 (dec_false fact2657) (dec_false fact2658) (dec_false fact2665)
    (dec_false fact2666) (dec_false fact2667) (dec_false fact2664) (dec_false fact2669) (dec_false
    fact2672) (dec_false fact2674) (dec_false fact2676) (dec_true fact2679) (dec_true fact2680)
    (dec_true fact2681) (dec_true fact2682) (dec_true fact2683) (dec_false fact2684) (dec_false
    fact2685) (dec_false fact2686) (dec_false fact2687) (dec_false fact2688) (dec_false fact2689)
    (dec_false fact2690) (dec_false fact2691) (dec_false fact2692) (dec_false fact2693) (dec_false
    fact2694) (dec_false fact2695) (dec_true fact2699) (dec_true fact2700) (dec_true fact2702)

/-- Existence of the indicated topological profile. -/
theorem existsRow1274 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939555840 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.IndiscreteLoopBlowUp (TopologyByExample.CircleTwoOrigins)), inferInstance,
    realises1274⟩
-- 100000000011111000000000000111: wedge(sierpinski-circle, circle-two-origins)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1275 : (T0Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TotallyDisconnectedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(ZeroDimensionalSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologyByExample.ScatteredSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins))) := ⟨fact2703, fact2704, fact2706, fact2708, fact2710,
    fact2711, fact2712, fact2713, fact2714, fact2715, fact2716, fact2717, fact2718, fact2719,
    fact2720, fact2721, fact2727, fact2728, fact2729, fact2730, fact2732, fact2734, fact2735,
    fact2737, fact2738, fact2740, fact2742, fact2743, fact2744, fact2745⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1275 : Core.studyRow (TopologyByExample.ClosedPointWedge
    (TopologyByExample.SierpinskiCircle) (TopologyByExample.CircleTwoOrigins)) = (fun i ↦
    (939555841 : Nat).testBit i.val) :=
  Core.mk_realises 939555841 (dec_true fact2703) (dec_false fact2704) (dec_false fact2706)
    (dec_false fact2708) (dec_false fact2710) (dec_false fact2711) (dec_false fact2712) (dec_false
    fact2713) (dec_false fact2714) (dec_false fact2715) (dec_true fact2716) (dec_true fact2717)
    (dec_true fact2718) (dec_true fact2719) (dec_true fact2720) (dec_false fact2721) (dec_false
    fact2727) (dec_false fact2728) (dec_false fact2729) (dec_false fact2730) (dec_false fact2732)
    (dec_false fact2734) (dec_false fact2735) (dec_false fact2737) (dec_false fact2738) (dec_false
    fact2740) (dec_false fact2742) (dec_true fact2743) (dec_true fact2744) (dec_true fact2745)

/-- Existence of the indicated topological profile. -/
theorem existsRow1275 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939555841 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (TopologyByExample.SierpinskiCircle)
    (TopologyByExample.CircleTwoOrigins)), inferInstance, realises1275⟩
-- 000000000011111100000000000111: product(circle-two-origins, indiscrete-reals)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1299 : (¬(T0Space ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(T1Space ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T2Space
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧ (¬(T25Space
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(RegularSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology
    (ℝ) ⊤)))) ∧ (¬(CompletelyRegularSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(NormalSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(CompletelyNormalSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(PerfectlyNormalSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (PreconnectedSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))) ∧
    (TopologyByExample.PathPreconnectedSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology
    (ℝ) ⊤))) ∧ (TopologyByExample.ArcConnectedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤))) ∧ (LocallyConnectedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤))) ∧ (LocallyPathConnectedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤))) ∧ (TopologyByExample.LocallyArcConnectedSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologyByExample.HasDispersionPoint ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallyDisconnectedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TotallySeparatedSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(ZeroDimensionalSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (¬(TopologyByExample.ScatteredSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧ (¬(DiscreteTopology
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ)
    ⊤)))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((TopologyByExample.CircleTwoOrigins) ×
    (WithTopology (ℝ) ⊤)))) ∧ (TopologyByExample.CountablyMetacompactSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))) ∧ (CompactSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))) ∧ (ParacompactSpace
    ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))) := ⟨fact2746, fact2747,
    fact2748, fact2749, fact2750, fact2751, fact2752, fact2753, fact2754, fact2755, fact2756,
    fact2757, fact2758, fact2759, fact2760, fact2761, fact2763, fact2764, fact2765, fact2766,
    fact2767, fact2768, fact2769, fact2770, fact2771, fact2772, fact2773, fact2774, fact2775,
    fact2776⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1299 : Core.studyRow ((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤))
    = (fun i ↦ (939588608 : Nat).testBit i.val) :=
  Core.mk_realises 939588608 (dec_false fact2746) (dec_false fact2747) (dec_false fact2748)
    (dec_false fact2749) (dec_false fact2750) (dec_false fact2751) (dec_false fact2752) (dec_false
    fact2753) (dec_false fact2754) (dec_false fact2755) (dec_true fact2756) (dec_true fact2757)
    (dec_true fact2758) (dec_true fact2759) (dec_true fact2760) (dec_true fact2761) (dec_false
    fact2763) (dec_false fact2764) (dec_false fact2765) (dec_false fact2766) (dec_false fact2767)
    (dec_false fact2768) (dec_false fact2769) (dec_false fact2770) (dec_false fact2771) (dec_false
    fact2772) (dec_false fact2773) (dec_true fact2774) (dec_true fact2775) (dec_true fact2776)

/-- Existence of the indicated topological profile. -/
theorem existsRow1299 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588608 : Nat).testBit i.val) :=
  ⟨((TopologyByExample.CircleTwoOrigins) × (WithTopology (ℝ) ⊤)), inferInstance, realises1299⟩
-- 110000000011111100000000000111: circle-two-origins

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1301 : (T0Space TopologyByExample.CircleTwoOrigins) ∧ (T1Space
    TopologyByExample.CircleTwoOrigins) ∧ (¬(T2Space TopologyByExample.CircleTwoOrigins)) ∧
    (¬(T25Space TopologyByExample.CircleTwoOrigins)) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace TopologyByExample.CircleTwoOrigins)) ∧
    (¬(RegularSpace TopologyByExample.CircleTwoOrigins)) ∧ (¬(CompletelyRegularSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(NormalSpace TopologyByExample.CircleTwoOrigins)) ∧
    (¬(CompletelyNormalSpace TopologyByExample.CircleTwoOrigins)) ∧ (¬(PerfectlyNormalSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (PreconnectedSpace TopologyByExample.CircleTwoOrigins) ∧
    (TopologyByExample.PathPreconnectedSpace TopologyByExample.CircleTwoOrigins) ∧
    (TopologyByExample.ArcConnectedSpace TopologyByExample.CircleTwoOrigins) ∧
    (LocallyConnectedSpace TopologyByExample.CircleTwoOrigins) ∧ (LocallyPathConnectedSpace
    TopologyByExample.CircleTwoOrigins) ∧ (TopologyByExample.LocallyArcConnectedSpace
    TopologyByExample.CircleTwoOrigins) ∧ (¬(TopologyByExample.BiconnectedSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TopologyByExample.HasDispersionPoint
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TopologyByExample.StronglyConnectedSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TopologyByExample.TotallyPathDisconnectedSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TotallyDisconnectedSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TotallySeparatedSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(ZeroDimensionalSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(TopologyByExample.ScatteredSpace
    TopologyByExample.CircleTwoOrigins)) ∧ (¬(DiscreteTopology TopologyByExample.CircleTwoOrigins))
    ∧ (¬(TopologicalSpace.MetrizableSpace TopologyByExample.CircleTwoOrigins)) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace TopologyByExample.CircleTwoOrigins)) ∧
    (TopologyByExample.CountablyMetacompactSpace TopologyByExample.CircleTwoOrigins) ∧
    (CompactSpace TopologyByExample.CircleTwoOrigins) ∧ (ParacompactSpace
    TopologyByExample.CircleTwoOrigins) := ⟨fact35, fact34, fact2705, fact2707, fact2709, fact2663,
    fact2668, fact2671, fact2673, fact2675, fact2678, fact2677, fact60, fact72, fact62, fact61,
    fact2777, fact2725, fact2722, fact67, fact2731, fact2733, fact65, fact2736, fact66, fact2739,
    fact2741, fact2698, fact2659, fact2701⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1301 : Core.studyRow (TopologyByExample.CircleTwoOrigins) = (fun i ↦ (939588611 :
    Nat).testBit i.val) :=
  Core.mk_realises 939588611 (dec_true fact35) (dec_true fact34) (dec_false fact2705) (dec_false
    fact2707) (dec_false fact2709) (dec_false fact2663) (dec_false fact2668) (dec_false fact2671)
    (dec_false fact2673) (dec_false fact2675) (dec_true fact2678) (dec_true fact2677) (dec_true
    fact60) (dec_true fact72) (dec_true fact62) (dec_true fact61) (dec_false fact2777) (dec_false
    fact2725) (dec_false fact2722) (dec_false fact67) (dec_false fact2731) (dec_false fact2733)
    (dec_false fact65) (dec_false fact2736) (dec_false fact66) (dec_false fact2739) (dec_false
    fact2741) (dec_true fact2698) (dec_true fact2659) (dec_true fact2701)

/-- Existence of the indicated topological profile. -/
theorem existsRow1301 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588611 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.CircleTwoOrigins), inferInstance, realises1301⟩
-- 100000011011111100000000000111: wedge(unit-interval, open-extension(butterfly-space))

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1307 : (T0Space (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧ (¬(T1Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(T2Space (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(T25Space
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(RegularSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (NormalSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)))) ∧ (CompletelyNormalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (¬(PerfectlyNormalSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)))) ∧ (TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)))) ∧ (LocallyConnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (LocallyPathConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (TopologyByExample.LocallyArcConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (¬(TopologyByExample.BiconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.HasDispersionPoint (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(TotallySeparatedSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(ZeroDimensionalSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))))) ∧ (¬(DiscreteTopology
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologicalSpace.MetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (¬(TopologicalSpace.IsCompletelyMetrizableSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))))) ∧ (TopologyByExample.CountablyMetacompactSpace
    (TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly)))) ∧ (CompactSpace (TopologyByExample.ClosedPointWedge
    (unitInterval) (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) ∧
    (ParacompactSpace (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly)))) := ⟨fact2778, fact2779,
    fact2780, fact2781, fact2782, fact2783, fact2784, fact2785, fact2786, fact2787, fact2788,
    fact2789, fact2790, fact2791, fact2792, fact2793, fact2795, fact2796, fact2794, fact2798,
    fact2800, fact2802, fact2804, fact2806, fact2808, fact2810, fact2812, fact2813, fact2815,
    fact2816⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1307 : Core.studyRow (TopologyByExample.ClosedPointWedge (unitInterval)
    (TopologyByExample.OpenExtension (TopologyByExample.Butterfly))) = (fun i ↦ (939588993 :
    Nat).testBit i.val) :=
  Core.mk_realises 939588993 (dec_true fact2778) (dec_false fact2779) (dec_false fact2780)
    (dec_false fact2781) (dec_false fact2782) (dec_false fact2783) (dec_false fact2784) (dec_true
    fact2785) (dec_true fact2786) (dec_false fact2787) (dec_true fact2788) (dec_true fact2789)
    (dec_true fact2790) (dec_true fact2791) (dec_true fact2792) (dec_true fact2793) (dec_false
    fact2795) (dec_false fact2796) (dec_false fact2794) (dec_false fact2798) (dec_false fact2800)
    (dec_false fact2802) (dec_false fact2804) (dec_false fact2806) (dec_false fact2808) (dec_false
    fact2810) (dec_false fact2812) (dec_true fact2813) (dec_true fact2815) (dec_true fact2816)

/-- Existence of the indicated topological profile. -/
theorem existsRow1307 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (939588993 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedPointWedge (unitInterval) (TopologyByExample.OpenExtension
    (TopologyByExample.Butterfly))), inferInstance, realises1307⟩
-- 100000000011011011100000000111: closed-extension(cantor-set)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1374 : (T0Space (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (¬(T1Space
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(T2Space
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(T25Space
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TopologyByExample.FunctionallyHausdorffSpace (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (¬(RegularSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(CompletelyRegularSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(NormalSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(CompletelyNormalSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (¬(PerfectlyNormalSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (PreconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (TopologyByExample.PathPreconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (¬(TopologyByExample.ArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (LocallyConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (LocallyPathConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧ (TopologyByExample.BiconnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (TopologyByExample.HasDispersionPoint
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (TopologyByExample.StronglyConnectedSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (¬(TotallyDisconnectedSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TotallySeparatedSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(ZeroDimensionalSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TopologyByExample.ScatteredSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(DiscreteTopology (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TopologicalSpace.MetrizableSpace (TopologyByExample.ClosedExtension (ℕ → Bool)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace (TopologyByExample.ClosedExtension (ℕ →
    Bool)))) ∧ (TopologyByExample.CountablyMetacompactSpace (TopologyByExample.ClosedExtension (ℕ →
    Bool))) ∧ (CompactSpace (TopologyByExample.ClosedExtension (ℕ → Bool))) ∧ (ParacompactSpace
    (TopologyByExample.ClosedExtension (ℕ → Bool))) := ⟨fact2048, fact2050, fact2052, fact2054,
    fact2056, fact2058, fact2060, fact2066, fact2070, fact2072, fact2598, fact2597, fact2601,
    fact2604, fact2603, fact2607, fact2818, fact2817, fact2063, fact2083, fact2085, fact2087,
    fact2089, fact2616, fact2618, fact2093, fact2095, fact2100, fact2102, fact2104⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1374 : Core.studyRow (TopologyByExample.ClosedExtension (ℕ → Bool)) = (fun i ↦
    (940010497 : Nat).testBit i.val) :=
  Core.mk_realises 940010497 (dec_true fact2048) (dec_false fact2050) (dec_false fact2052)
    (dec_false fact2054) (dec_false fact2056) (dec_false fact2058) (dec_false fact2060) (dec_false
    fact2066) (dec_false fact2070) (dec_false fact2072) (dec_true fact2598) (dec_true fact2597)
    (dec_false fact2601) (dec_true fact2604) (dec_true fact2603) (dec_false fact2607) (dec_true
    fact2818) (dec_true fact2817) (dec_true fact2063) (dec_false fact2083) (dec_false fact2085)
    (dec_false fact2087) (dec_false fact2089) (dec_false fact2616) (dec_false fact2618) (dec_false
    fact2093) (dec_false fact2095) (dec_true fact2100) (dec_true fact2102) (dec_true fact2104)

/-- Existence of the indicated topological profile. -/
theorem existsRow1374 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (940010497 : Nat).testBit i.val) :=
  ⟨(TopologyByExample.ClosedExtension (ℕ → Bool)), inferInstance, realises1374⟩
-- 000001111100000000000010000111: sum(cantor-set, indiscrete-pair)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1399 : (¬(T0Space ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T1Space ((ℕ → Bool) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(T2Space ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(T25Space ((ℕ
    → Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.FunctionallyHausdorffSpace ((ℕ →
    Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (RegularSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧
    (CompletelyRegularSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧ (NormalSpace ((ℕ → Bool) ⊕
    (WithTopology Bool ⊤))) ∧ (CompletelyNormalSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧
    (PerfectlyNormalSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧ (¬(PreconnectedSpace ((ℕ → Bool)
    ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace ((ℕ → Bool) ⊕
    (WithTopology Bool ⊤)))) ∧ (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ⊕ (WithTopology
    Bool ⊤)))) ∧ (¬(LocallyConnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.BiconnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TotallyDisconnectedSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (¬(TotallySeparatedSpace
    ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧ (ZeroDimensionalSpace ((ℕ → Bool) ⊕ (WithTopology Bool
    ⊤))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(DiscreteTopology ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.MetrizableSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (¬(TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧
    (CompactSpace ((ℕ → Bool) ⊕ (WithTopology Bool ⊤))) ∧ (ParacompactSpace ((ℕ → Bool) ⊕
    (WithTopology Bool ⊤))) := ⟨fact2819, fact2820, fact2821, fact2822, fact2823, fact2824,
    fact2825, fact2826, fact2827, fact2828, fact2829, fact2830, fact2831, fact2832, fact2833,
    fact2834, fact2835, fact2836, fact2837, fact2838, fact2839, fact2840, fact2841, fact2842,
    fact2843, fact2844, fact2845, fact2846, fact2847, fact2848⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1399 : Core.studyRow ((ℕ → Bool) ⊕ (WithTopology Bool ⊤)) = (fun i ↦ (943719392 :
    Nat).testBit i.val) :=
  Core.mk_realises 943719392 (dec_false fact2819) (dec_false fact2820) (dec_false fact2821)
    (dec_false fact2822) (dec_false fact2823) (dec_true fact2824) (dec_true fact2825) (dec_true
    fact2826) (dec_true fact2827) (dec_true fact2828) (dec_false fact2829) (dec_false fact2830)
    (dec_false fact2831) (dec_false fact2832) (dec_false fact2833) (dec_false fact2834) (dec_false
    fact2835) (dec_false fact2836) (dec_false fact2837) (dec_false fact2838) (dec_false fact2839)
    (dec_false fact2840) (dec_true fact2841) (dec_false fact2842) (dec_false fact2843) (dec_false
    fact2844) (dec_false fact2845) (dec_true fact2846) (dec_true fact2847) (dec_true fact2848)

/-- Existence of the indicated topological profile. -/
theorem existsRow1399 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (943719392 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) ⊕ (WithTopology Bool ⊤)), inferInstance, realises1399⟩
-- 111111111100000000010000011111: sum(cantor-set, pseudo-arc)

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1441 : (T0Space ((ℕ → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (T1Space ((ℕ → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T2Space ((ℕ → Bool)
    ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧ (T25Space ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.FunctionallyHausdorffSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (RegularSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyRegularSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (NormalSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompletelyNormalSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (PerfectlyNormalSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(PreconnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.PathPreconnectedSpace
    ((ℕ → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.ArcConnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyConnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(LocallyPathConnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.LocallyArcConnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.BiconnectedSpace ((ℕ
    → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.HasDispersionPoint ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (¬(TotallyDisconnectedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TotallySeparatedSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(ZeroDimensionalSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(TopologyByExample.ScatteredSpace ((ℕ →
    Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (¬(DiscreteTopology ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)))) ∧ (TopologicalSpace.MetrizableSpace ((ℕ →
    Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧
    (TopologyByExample.CountablyMetacompactSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (CompactSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) ∧ (ParacompactSpace ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space))) := ⟨fact2849, fact2850, fact2851, fact2852,
    fact2853, fact2854, fact2855, fact2856, fact2857, fact2858, fact2860, fact2861, fact2862,
    fact2863, fact2864, fact2865, fact2866, fact2868, fact2869, fact2870, fact2871, fact2872,
    fact2873, fact2874, fact2875, fact2876, fact2878, fact2879, fact2880, fact2881⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1441 : Core.studyRow ((ℕ → Bool) ⊕
    (TopologyByExample.PseudoArcConstruction.Space)) = (fun i ↦ (1040712703 : Nat).testBit i.val)
    :=
  Core.mk_realises 1040712703 (dec_true fact2849) (dec_true fact2850) (dec_true fact2851) (dec_true
    fact2852) (dec_true fact2853) (dec_true fact2854) (dec_true fact2855) (dec_true fact2856)
    (dec_true fact2857) (dec_true fact2858) (dec_false fact2860) (dec_false fact2861) (dec_false
    fact2862) (dec_false fact2863) (dec_false fact2864) (dec_false fact2865) (dec_false fact2866)
    (dec_false fact2868) (dec_false fact2869) (dec_true fact2870) (dec_false fact2871) (dec_false
    fact2872) (dec_false fact2873) (dec_false fact2874) (dec_false fact2875) (dec_true fact2876)
    (dec_true fact2878) (dec_true fact2879) (dec_true fact2880) (dec_true fact2881)

/-- Existence of the indicated topological profile. -/
theorem existsRow1441 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1040712703 : Nat).testBit i.val) :=
  ⟨((ℕ → Bool) ⊕ (TopologyByExample.PseudoArcConstruction.Space)), inferInstance, realises1441⟩
-- 111111111100000000011110011111: cantor-set

/-- Properties of a space witnessing the indicated topological profile. -/
theorem witness1443 : (T0Space (ℕ → Bool)) ∧ (T1Space (ℕ → Bool)) ∧ (T2Space (ℕ → Bool)) ∧
    (T25Space (ℕ → Bool)) ∧ (TopologyByExample.FunctionallyHausdorffSpace (ℕ → Bool)) ∧
    (RegularSpace (ℕ → Bool)) ∧ (CompletelyRegularSpace (ℕ → Bool)) ∧ (NormalSpace (ℕ → Bool)) ∧
    (CompletelyNormalSpace (ℕ → Bool)) ∧ (PerfectlyNormalSpace (ℕ → Bool)) ∧ (¬(PreconnectedSpace
    (ℕ → Bool))) ∧ (¬(TopologyByExample.PathPreconnectedSpace (ℕ → Bool))) ∧
    (¬(TopologyByExample.ArcConnectedSpace (ℕ → Bool))) ∧ (¬(LocallyConnectedSpace (ℕ → Bool))) ∧
    (¬(LocallyPathConnectedSpace (ℕ → Bool))) ∧ (¬(TopologyByExample.LocallyArcConnectedSpace (ℕ →
    Bool))) ∧ (¬(TopologyByExample.BiconnectedSpace (ℕ → Bool))) ∧
    (¬(TopologyByExample.HasDispersionPoint (ℕ → Bool))) ∧
    (¬(TopologyByExample.StronglyConnectedSpace (ℕ → Bool))) ∧
    (TopologyByExample.TotallyPathDisconnectedSpace (ℕ → Bool)) ∧ (TotallyDisconnectedSpace (ℕ →
    Bool)) ∧ (TotallySeparatedSpace (ℕ → Bool)) ∧ (ZeroDimensionalSpace (ℕ → Bool)) ∧
    (¬(TopologyByExample.ScatteredSpace (ℕ → Bool))) ∧ (¬(DiscreteTopology (ℕ → Bool))) ∧
    (TopologicalSpace.MetrizableSpace (ℕ → Bool)) ∧ (TopologicalSpace.IsCompletelyMetrizableSpace
    (ℕ → Bool)) ∧ (TopologyByExample.CountablyMetacompactSpace (ℕ → Bool)) ∧ (CompactSpace (ℕ →
    Bool)) ∧ (ParacompactSpace (ℕ → Bool)) := ⟨Shared01.fact861, Shared01.fact829,
    Shared01.fact864, Shared01.fact876, Shared01.fact849, Shared01.fact853, Shared01.fact839,
    Shared00.fact74, Shared00.fact45, fact2207, Shared00.fact49, Shared00.fact39, Shared00.fact40,
    Shared00.fact72, Shared00.fact70, Shared00.fact71, fact2882, fact2887, Shared00.fact81,
    Shared01.fact871, Shared01.fact868, Shared01.fact873, Shared00.fact93, Shared00.fact78,
    Shared01.fact835, Shared00.fact73, fact2877, Shared00.fact55, Shared01.fact843,
    Shared00.fact75⟩

/-- Properties of a space witnessing the indicated topological profile. -/
theorem realises1443 : Core.studyRow (ℕ → Bool) = (fun i ↦ (1048052735 : Nat).testBit i.val) :=
  Core.mk_realises 1048052735 (dec_true Shared01.fact861) (dec_true Shared01.fact829) (dec_true
    Shared01.fact864) (dec_true Shared01.fact876) (dec_true Shared01.fact849) (dec_true
    Shared01.fact853) (dec_true Shared01.fact839) (dec_true Shared00.fact74) (dec_true
    Shared00.fact45) (dec_true fact2207) (dec_false Shared00.fact49) (dec_false Shared00.fact39)
    (dec_false Shared00.fact40) (dec_false Shared00.fact72) (dec_false Shared00.fact70) (dec_false
    Shared00.fact71) (dec_false fact2882) (dec_false fact2887) (dec_false Shared00.fact81)
    (dec_true Shared01.fact871) (dec_true Shared01.fact868) (dec_true Shared01.fact873) (dec_true
    Shared00.fact93) (dec_false Shared00.fact78) (dec_false Shared01.fact835) (dec_true
    Shared00.fact73) (dec_true fact2877) (dec_true Shared00.fact55) (dec_true Shared01.fact843)
    (dec_true Shared00.fact75)

/-- Existence of the indicated topological profile. -/
theorem existsRow1443 : ∃ X : Type, ∃ t : TopologicalSpace X, @Core.studyRow X t = (fun i ↦
    (1048052735 : Nat).testBit i.val) :=
  ⟨(ℕ → Bool), inferInstance, realises1443⟩

end TopologyByExample.Slices.ConnectednessSeparationCovering.Witnesses.Shard01
